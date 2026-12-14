-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0008
import OAI.Fused.B0339
import OAI.Fused.B0261x1
import OAI.Fused.B0299x6
import OAI.Computability.BorderVNP.CubeLabelNative
import OAI.Fused.B0308x1
import OAI.Fused.B0358
import OAI.Fused.B0253x1
import OAI.Fused.B0270x0
import OAI.Fused.B0279x8
import OAI.Fused.B0327x1
import OAI.Fused.B0367x2
import OAI.Fused.B0336
import OAI.Computability.BorderVNP.CubeHostScatterTeamClock
import OAI.Fused.B0309x0
import OAI.Fused.B0384a
import OAI.Fused.B0313
import OAI.Fused.B0342x1
import OAI.Fused.B0364
import OAI.Fused.B0251x0

-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClock
section
/-! # Physical clock of the public grouping passes of Section 8

All cable and delivery rows are charged, including the vacant rows in the
producer's rectangle. Only the compact declaration reader and its installer
depend on the binary word widths. The threshold for the entire grouping
stage is independent of the number of processors and of the stored words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube Filter TeamScales

/-- Charges for the descriptor scans in `scheduleGroups`, in native execution
order, excluding the two compact binary header passes. -/
def descriptorTicks (l : LabelIndex.Layout) (m : ℕ → ℕ) (z axes : ℕ)
    (g : GroupWeights.Layout) (t : TeamNative.Layout) :=
  LabelIndex.directoryTicks l z m +
    (NativeIntervals.setup.slots+(4*l.labels^2+2)+(2+l.cableCount*(NativeIntervals.cableStep.slots+1))) +
    (16+5*axes) +
    (CubeLengths.minSetup.slots+CubeLengths.pivot.slots+axes*(CubeLengths.minBody.slots+1)+2) +
    GroupWeights.checkedTicks g t + (CellBanks.setup.slots+l.cells*15+1) +
    (30+(l.labels*l.labels)*(24+27*axes)) +
    (Transmission.DataWriter.setup.slots+l.deliveryCount*(Transmission.DataWriter.step.slots+1)+5) +
    SharedRows.budget g.groups

/-- The native scalar header installer, compact field decoder and dense column
totals use these two binary widths of the physical header. -/
def declarationTicks (p : HeaderDecode.Layout) (dimension selectorBits : ℕ) :=
  (95+dimension+selectorBits+4*p.cw+4*p.rw) +
    (HeaderDecode.cost p+HeaderTotals.cost p.a (p.d*p.d))

/-- The entire descriptor charge is bounded at the original grid size. The
argument only needs the total number of reserved source rows, even when many
final cells are empty. -/
theorem descriptorTicks_le_envelope (l : LabelIndex.Layout) (m : ℕ → ℕ) (z a B V M : ℕ)
    (g : GroupWeights.Layout) (t : TeamNative.Layout) (hz : l.labels=z+1)
    (cells : g.cells=l.cells) (groups : t.groups=g.groups) (teams : t.r+1 ≤ g.groups)
    (alphabet : g.groups ≤ l.labels) (rows : 1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1)) :
    descriptorTicks l m z a g t ≤ MeanChoice.scanEnvelope (2048*(a+1)*B) V M l.labels := by
  let N := 1+l.cells+l.cableCount+l.deliveryCount
  let P := (l.labels+1)^6
  let H := (a+1)*N*P
  have np : 1 ≤ N := by dsimp [N]; omega
  have pp : 1 ≤ P := pow_pos (Nat.zero_lt_succ _) _
  have base : N*P ≤ H := by dsimp [H]; rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have nH : N ≤ H := (Nat.le_mul_of_pos_right _ pp).trans base
  have pH : P ≤ H := (Nat.le_mul_of_pos_left _ np).trans base
  have sq : (l.labels+1)^2 ≤ P := Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide)
  have cube : (l.labels+1)^3 ≤ P := Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide)
  have lsq : l.labels*l.labels ≤ P := (Nat.mul_self_le_mul_self (Nat.le_succ _)).trans (by simpa only [pow_two] using sq)
  have gsq : g.groups*g.groups ≤ H := (Nat.mul_self_le_mul_self alphabet).trans (lsq.trans pH)
  have gteam : g.groups*(t.r+1) ≤ H := (Nat.mul_le_mul_left _ teams).trans gsq
  have gd : g.groups ≤ H := (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans gteam
  have td := teams.trans gd
  have one := np.trans nH
  have ap : (a+1)*P ≤ H := by
    dsimp only [H]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ np)
  have aH : a ≤ H := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ pp).trans ap)
  have pA : l.labels*l.labels*a ≤ H := by
    rw [Nat.mul_comm _ a]
    exact (Nat.mul_le_mul (Nat.le_succ _) lsq).trans ap
  have label := (LabelIndex.directoryTicks_le l m z hz).trans
    ((Nat.mul_le_mul_right _ (Nat.le_refl (600*N))).trans (Nat.mul_le_mul_left (600*N) cube))
  have labH : LabelIndex.directoryTicks l z m ≤ 600*H := by
    rw [Nat.mul_assoc] at label
    exact label.trans (Nat.mul_le_mul_left 600 base)
  have sh := SharedRows.budget_le g.groups
  change SharedRows.budget g.groups ≤ 91*(g.groups+1)^2 at sh
  have shH := sh.trans (Nat.mul_le_mul_left 91 ((Nat.pow_le_pow_left (Nat.succ_le_succ alphabet) 2).trans (sq.trans pH)))
  have lc : l.cells ≤ H := (show _ ≤ N by dsimp [N]; omega).trans nH
  have le : l.cableCount ≤ H := (show _ ≤ N by dsimp [N]; omega).trans nH
  have ld : l.deliveryCount ≤ H := (show _ ≤ N by dsimp [N]; omega).trans nH
  have ls := lsq.trans pH
  unfold descriptorTicks
  rw [GroupWeights.checkedTicks_eq _ _ groups,cells,pow_two]
  change LabelIndex.directoryTicks l z m + (28+(4*(l.labels*l.labels)+2)+(2+l.cableCount*23)) +
    (16+5*a)+(24+2+a*11+2)+
    (124+13*g.groups+21*(g.groups*g.groups)+13*l.cells+13*(t.r+1)+12*(g.groups*(t.r+1)))+
    (52+l.cells*15+1)+(30+(l.labels*l.labels)*(24+27*a))+(41+l.deliveryCount*43+5)+
    SharedRows.budget g.groups ≤ _
  have expand : (l.labels*l.labels)*(24+27*a) = 24*(l.labels*l.labels)+27*(l.labels*l.labels*a) := by ring
  rw [expand]
  calc
    _ ≤ 2048*H := by omega
    _ ≤ MeanChoice.scanEnvelope (2048*(a+1)*B) V M l.labels := by
      unfold H MeanChoice.scanEnvelope
      have h := Nat.mul_le_mul_left (2048*(a+1)) (Nat.mul_le_mul_right P rows)
      dsimp only [N,P]
      simpa only [Nat.mul_assoc] using h

/-- Binary work is linear in the installed field width and quadratic in the
symbol alphabet, including every lower-triangle padding cell. -/
theorem declarationTicks_le (p : HeaderDecode.Layout) (n bits w : ℕ) (hn : n ≤ p.a)
    (cw : p.cw ≤ w) (rw : p.rw ≤ w) :
    declarationTicks p n bits ≤ 256*(p.a+bits+1)*(p.d+1)^2*(w+1) := by
  change 95+n+bits+4*p.cw+4*p.rw+
    (77+(4+p.cw*12+1+3+(4+((p.d*p.d*p.a)*(3+(4+p.rw*12+1+3+1+1)+3+1)+1)))+
      (3+p.a*(7*(p.d*p.d)+7))) ≤ _
  calc
    _ ≤ 95+p.a+bits+4*w+4*w+
      (77+(4+w*12+1+3+(4+((p.d*p.d*p.a)*(3+(4+w*12+1+3+1+1)+3+1)+1)))+
        (3+p.a*(7*(p.d*p.d)+7))) := by gcongr
    _ ≤ _ := by
      simp only [pow_two]
      ring_nf
      omega

/-- Simultaneous public and word-dependent bounds. Each term is the sum of
actual native pass allowances. The public part uses the original tile and
reserved-row counts and the local part uses the width of the machine word. -/
theorem eventually_scheduleTicks {α ξ : ℝ} (hα : 0 < α) (a bits B C D : ℕ) (small : α*a < 1/10^6) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V M z w : ℕ) (l : LabelIndex.Layout) (m : ℕ → ℕ)
      (g : GroupWeights.Layout) (t : TeamNative.Layout) (p : HeaderDecode.Layout),
      1 ≤ r → 1 ≤ R → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) → (M:ℝ) ≤ (n:ℝ)^(1/100:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1) →
      l.labels=Routing.labelCount a α n → l.labels=z+1 → g.cells=l.cells → t.groups=g.groups →
      t.r+1 ≤ g.groups → g.groups ≤ l.labels → p.d=g.groups → p.a=a →
      p.cw ≤ w → p.rw ≤ w → w ≤ logWidth r n ^ D →
      (descriptorTicks l m z a g t:ℝ) ≤ publicWork a α r n R ∧
      (declarationTicks p (a-1) bits:ℝ) ≤ (512*(a+bits+1):ℕ)*localWork a D α ξ r n R := by
  filter_upwards [MeanChoice.eventually_scanEnvelope hα a small (2048*(a+1)*B) C,eventually_ge_atTop 1] with n bound hn
  intro r R V M z w l m g t p hr hR Vcap Mcap rows Z hz cells groups teams alph d axes cw rw width
  constructor
  · have h := descriptorTicks_le_envelope l m z a B V M g t hz cells groups teams alph rows
    rw [Z] at h
    have cap := (Nat.cast_le (α:=ℝ)).mpr h |>.trans (bound r V M hr Vcap Mcap).le
    unfold publicWork
    norm_num1 at cap ⊢
    linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  · have cap := declarationTicks_le p (a-1) bits w (by omega) cw rw
    let L := logWidth r n^D
    have lp : 1 ≤ L := Nat.one_le_pow _ _ (GeometryAdviceRate.indexWidths hr hn).1
    have wp : w+1 ≤ 2*L := by change w ≤ L at width; omega
    have dz : p.d+1 ≤ Routing.labelCount a α n+R := by omega
    have pos : 1 ≤ Routing.labelCount a α n+R := by omega
    have top := (Nat.pow_le_pow_left dz 2).trans (Nat.pow_le_pow_right pos (by decide : 2≤10))
    have b := cap.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ top) wp)
    rw [axes] at b
    have cast := (Nat.cast_le (α:=ℝ)).mpr b
    push_cast at cast ⊢
    unfold localWork
    dsimp only [L] at cast
    push_cast at cast
    nlinarith only [cast,show 0 ≤ ((512:ℝ)*(a+bits+1))*(exterior ξ r n:ℝ)*(logWidth r n:ℝ)^D by positivity]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockRuns
section
/-! # Measured native grouping work on the actual boundary memories

The eleven boundary checks are the frame reads, representability and
non-aliasing premises of the individual word programs. A failed validation
has no returning run. Every returning execution with the indicated layout
satisfies the clock derived from the counted native loops.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube

/-- Concrete placements of the public arrays at their stages. -/
structure Placements where
  /-- Processed cable interval directory. -/
  intervals : NativeIntervals.Layout
  /-- Scalar data used to install the secondary header. -/
  header : CubeHeaderInstall.Inputs
  /-- Base of the copied broadcast. -/
  broadcast : ℕ
  /-- Address of the little-endian powers table. -/
  powers : ℕ
  /-- Histogram of local traffic by symbol. -/
  groups : GroupWeights.Layout
  /-- Owner and team load arrays. -/
  teams : TeamNative.Layout
  /-- True per-team exterior budget. -/
  exterior : ℕ
  /-- Computed two-word cell entries. -/
  banks : CellBanks.Layout
  /-- The full product-label pair directory. -/
  pairs : PairDirectory.Layout
  /-- Shared intervals appended to the data demand prefix. -/
  shared : SharedRows.Layout

private theorem bounded_cost {w k : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} {post : NatState → Prop} (r : Runs pub mac c s m es t mt)
    (det : c.deterministic=true) (b : BoundedRun pub mac c s m k post) : traceCost es ≤ k := by
  obtain ⟨fs,u,mu,r',h,_⟩ := b
  obtain ⟨rfl,_,_⟩ := r'.unique_of_deterministic det r
  exact h

private theorem checked_cost {w k : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} {ok : Prop} {post : NatState → Prop} (r : Runs pub mac c s m es t mt)
    (det : c.deterministic=true) (test : TestRun pub mac c s m k ok post) : traceCost es ≤ k :=
  bounded_cost r det (test.complete (test.sound r).1)

/-- A word fragment and its clock derived from raw operands at entry. -/
structure Pass {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) where
  /-- Native instructions. -/
  code : Code
  /-- Computed allowance. -/
  ticks : ℕ
  /-- Required addresses, field contents and representable values. -/
  ready : Memory w → Prop
  /-- Bound on every returning execution at a ready memory. -/
  measured : ∀ {s m es t mt}, ready m → Runs pub mac code s m es t mt → traceCost es ≤ ticks

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- The actual frame satisfies each successive operand precondition on all
memories returned by the preceding fragments. -/
def AtEntries : List (Pass pub mac) → Bank w → Memory w → Prop
  | [], _, _ => True
  | p :: ps, s, m => p.ready m ∧ ∀ es t mt, Runs pub mac p.code s m es t mt → AtEntries ps t mt

private theorem block_cost (ps : List (Pass pub mac)) (nonempty : ps ≠ []) {s m es t mt}
    (ready : AtEntries pub mac ps s m) (run : Runs pub mac (.block (ps.map Pass.code)) s m es t mt) :
    traceCost es ≤ (ps.map Pass.ticks).sum := by
  induction ps generalizing s m es t mt with
  | nil => contradiction
  | cons p tail ih =>
    cases tail with
    | nil => simpa using p.measured ready.1 run
    | cons q qs =>
      obtain ⟨e,u,mu,f,rfl,first,rest⟩ := CellDispatch.seq_split run
      simpa only [traceCost,VPVNP.RAMBuckets.cost_append,List.map_cons,List.sum_cons] using
        Nat.add_le_add (p.measured ready.1 first) (ih (by simp) (ready.2 e u mu first) rest)

private def labels (z : ℕ) (m₀ : Memory w) : Pass pub mac :=
  let base := (pub 0).val
  let old := readings m₀
  let l := LabelIndex.layout base old
  let lab := old (base+48)
  ⟨LabelIndex.directoryProgram,LabelIndex.directoryTicks l z old,fun m =>
    m=m₀ ∧ LabelIndex.Endpoints l old ∧ LabelIndex.Allocated l ∧ l.labels=z+1 ∧
    lab+l.cells ≤ l.heads ∧ base+56 < l.heads ∧ l.dataMean+l.labels ≤ 2^w ∧
    LabelIndex.wordEnvelope l.labels (LabelIndex.inputWidth l old) < 2^w,
    by
      rintro s m es t mt ⟨rfl,ep,alloc,sz,sep,frame,room,cap⟩ run
      obtain ⟨fs,u,mu,other,b,_⟩ := LabelIndex.native_table_codes pub mac z s m ep alloc sz sep frame room cap
      obtain ⟨rfl,_,_⟩ := other.unique_of_deterministic LabelIndex.directoryProgram_deterministic run
      exact b⟩

private def intervals (l : LabelIndex.Layout) (p : Placements) : Pass pub mac :=
  let i := p.intervals
  ⟨NativeIntervals.prepare,NativeIntervals.setup.slots+(4*l.labels^2+2)+(2+l.cableCount*(NativeIntervals.cableStep.slots+1)),
    fun m => i.Fits w (readings m) ∧ (pub 0).val=i.frame ∧ i.Fields (readings m) ∧ i.alphabet=l.labels ∧ i.count=l.cableCount,
    by
      rintro s m es t mt ⟨fit,base,fields,z,rows⟩ run
      simpa only [← z,← rows] using bounded_cost run (by decide) (NativeIntervals.run_prepare pub mac i s m fit base fields)⟩

private def powers (p : Placements) : Pass pub mac :=
  let d := p.header.d
  let a := p.header.a
  ⟨CubePowers.install,16+5*a,fun m =>
    readings m (readings pub 0+59)=d ∧ readings m (readings pub 0+60)=a ∧
    readings m (readings pub 0+62)=p.powers ∧ 1 ≤ d ∧ readings pub 0+62 < 2^w ∧ p.powers+a < 2^w ∧ d^a < 2^w,
    by
      rintro s m es t mt ⟨hd,ha,hb,positive,base,room,count⟩ run
      exact bounded_cost run (by decide) (CubePowers.install_run pub mac s m d a p.powers hd ha hb positive base room count)⟩

private def installHeader (n bits : ℕ) (p : Placements) : Pass pub mac :=
  let h := p.header
  ⟨CubeHeaderInstall.install n bits,h.cost n bits,fun m => h.Loaded (readings pub) (readings m) ∧ h.Fits w n bits (readings pub 0),
    by
      rintro s m es t mt ⟨load,fit⟩ run
      exact bounded_cost run (CubeHeaderInstall.install_deterministic ..) (CubeHeaderInstall.install_run pub mac s m h load fit)⟩

private def decodeHeader (p : Placements) : Pass pub mac :=
  let d := p.header.decoder p.broadcast
  ⟨HeaderDecode.program,HeaderDecode.cost d + HeaderTotals.cost d.a (d.d*d.d),fun m =>
    HeaderDecode.Fits d w ∧ HeaderDecode.AtFrame d (readings pub) (readings m) ∧
    readings pub 0+63 < 2^w ∧ d.header+12 < 2^w ∧ d.totals+d.a ≤ 2^w ∧
    (d.dense+d.entries ≤ d.totals ∨ d.totals+d.a ≤ d.dense) ∧ d.d*d.d*d.cap < 2^w,
    by
      rintro s m es t mt ⟨fit,fields,base,header,totals,apart,sumFits⟩ run
      exact checked_cost run (by decide) (HeaderDecode.program_run _ _ _ fit fields base header totals apart sumFits)⟩

private def minimum (p : Placements) : Pass pub mac :=
  ⟨CubeLengths.minimum,CubeLengths.minSetup.slots+CubeLengths.pivot.slots+p.header.a*(CubeLengths.minBody.slots+1)+2,
    fun m => CubeLengths.Fits w (readings pub) (readings m) ∧
      (CubeLengths.layout (readings pub) (readings m)).coordinates=p.header.a,
    by
      rintro s m es t mt ⟨fit,axes⟩ run
      simpa only [axes] using checked_cost run (by decide) (CubeLengths.minimum_run s m fit)⟩

private def assign (p : Placements) : Pass pub mac :=
  let g := p.groups
  let t := p.teams
  let X := p.exterior
  ⟨GroupWeights.checkedSchedule,GroupWeights.checkedTicks g t,fun m =>
    readings pub 0=g.frame ∧ GroupWeights.CheckedFrame g t (readings m) w X ∧
    ∑ i ∈ Finset.range g.groups,g.weight (readings m) i < 2^w,
    by
      rintro s m es u mu ⟨base,h,sumFits⟩ run
      let first := GroupWeights.run_schedule pub mac g t s m base h.fields h.setup h.fits h.allocated h.frameFit h.frame
        h.groups h.weights h.keepAssign sumFits
      let test := GroupWeights.checked_test pub mac g t s m X first _ rfl (base ▸ h.budgetFields)
        (base ▸ h.budgetFits) (base ▸ h.keepBudget)
      exact checked_cost run (by decide) test⟩

private def cellBanks (l : LabelIndex.Layout) (p : Placements) : Pass pub mac :=
  let b := p.banks
  ⟨CellBanks.install,CellBanks.setup.slots+l.cells*15+1,fun m =>
    readings pub 0=b.frame ∧ b.Fields (readings m) ∧ b.Fits w ∧ b.cells=l.cells,
    by
      rintro s m es t mt ⟨base,fields,fit,cells⟩ run
      simpa only [cells] using bounded_cost run (by decide) (CellBanks.install_run pub mac b s m base fields fit)⟩

private def pairs (l : LabelIndex.Layout) (p : Placements) : Pass pub mac :=
  let v := p.pairs
  ⟨PairDirectory.directory,30+l.labels*l.labels*(24+27*p.header.a),fun m =>
    v.Fits w ∧ (pub 0).val=v.frame ∧ v.Fields (readings m) ∧ v.Z=l.labels ∧ v.axes=p.header.a,
    by
      rintro s m es t mt ⟨fit,base,fields,z,axes⟩ run
      simpa only [PairDirectory.Layout.count,z,axes] using
        (PairDirectory.directory_image_of_run pub mac v fit base fields run).1⟩

private def data (l : LabelIndex.Layout) : Pass pub mac :=
  ⟨Transmission.DataWriter.program,Transmission.DataWriter.setup.slots+l.deliveryCount*(Transmission.DataWriter.step.slots+1)+5,
    fun m => let d := Transmission.DataWriter.layout (readings pub) (readings m)
      (pub 0).val+72 < 2^w ∧ 0 < d.pins.teams ∧ d.pins.stride < 2^w ∧
      d.output+d.count*7 < 2^w ∧ Transmission.DataWriter.Separate d (readings m) ∧
      (∀ i < d.count, Transmission.DataWriter.RowFits w d (readings m) i) ∧ d.count=l.deliveryCount,
    by
      rintro s m es t mt ⟨base,teams,stride,endFit,apart,rowFit,count⟩ run
      obtain ⟨fs,u,other,b⟩ := Transmission.DataWriter.program_runs pub mac s m base teams stride endFit apart rowFit
      obtain ⟨rfl,_,_⟩ := other.unique_of_deterministic (by decide) run
      simpa only [count] using b⟩

private def sharedRows (p : Placements) : Pass pub mac :=
  let x := p.shared
  ⟨SharedRows.program,SharedRows.budget p.groups.groups,fun m =>
    x.Fits w (readings m) ∧ (pub 0).val=x.frame ∧ x.Fields (readings m) ∧ x.groups=p.groups.groups,
    by
      rintro s m es t mt ⟨fit,base,fields,g⟩ run
      simpa only [g] using bounded_cost run (by decide) (SharedRows.run_program pub mac x s m fit base fields)⟩

/-- The native stage checks in the precise sequence of `scheduleGroups`. -/
def passes (z n bits : ℕ) (m : Memory w) (p : Placements) : List (Pass pub mac) :=
  let l := LabelIndex.layout (pub 0).val (readings m)
  [labels pub mac z m,intervals pub mac l p,powers pub mac p,installHeader pub mac n bits p,
    decodeHeader pub mac p,minimum pub mac p,assign pub mac p,cellBanks pub mac l p,pairs pub mac l p,
    data pub mac l,sharedRows pub mac p]

/-- Every returning execution incurs at most the sum of the two measured
components. The only hypotheses on the path are the public input, word-room
and layout predicates at each preceding fragment's output. -/
theorem scheduleGroups_traceCost (z n bits : ℕ) (p : Placements) {s m es t mt}
    (ready : AtEntries pub mac (passes pub mac z n bits m p) s m)
    (run : Runs pub mac (scheduleGroups n bits) s m es t mt) :
    let l := LabelIndex.layout (pub 0).val (readings m)
    traceCost es ≤ descriptorTicks l (readings m) z p.header.a p.groups p.teams +
      declarationTicks (p.header.decoder p.broadcast) n bits := by
  let ps := passes pub mac z n bits m p
  have charged := block_cost pub mac ps (by simp [ps,passes]) ready run
  apply charged.trans_eq
  simp only [ps,passes,labels,intervals,powers,installHeader,decodeHeader,minimum,assign,cellBanks,
    pairs,data,sharedRows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    descriptorTicks,declarationTicks,CubeHeaderInstall.Inputs.cost,CubeHeaderInstall.Inputs.decoder]
  ac_rfl

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockSparse
section
/-! # The physical sparse exterior directory clock

The fragment producer rereads both cable endpoints and the actual compacted
delivery directory. The stable bucket scans one quadruple per occupied span
and a header for each cell. Their combined clock is bounded by the descriptor
charge at the same row counts, including vacant cable and delivery rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Diagonal.ExternalSew.Fragments

/-- The actual public fragment and bucket loop bounds. -/
def fragmentDirectoryTicks (f : FragmentRows.Layout) (m : ℕ → ℕ) :=
  256*(2*f.host.count+f.count+1)+(31+19*f.cells+38*(f.stream m).length)

/-- Each physical input row and occupied stream row fits a constant number
of the original descriptor scan's steps. -/
theorem fragmentDirectory_le (f : FragmentRows.Layout) (m : ℕ → ℕ)
    (l : LabelIndex.Layout) (before : ℕ → ℕ) (z a : ℕ) (g : GroupWeights.Layout) (t : TeamNative.Layout)
    (cables : f.host.count ≤ l.cableCount) (rows : f.count ≤ l.deliveryCount) (cells : f.cells ≤ l.cells) :
    fragmentDirectoryTicks f m ≤ 32*descriptorTicks l before z a g t := by
  have compact : (f.stream m).length ≤ 2*f.host.count+f.count := by
    simpa only [FragmentRows.Layout.stream,List.length_map,List.length_range] using
      stream_length f.host m (fun c => m (f.supplied+c)) ((List.range f.count).map (f.row m))
  unfold fragmentDirectoryTicks descriptorTicks
  change _ ≤ 32*(LabelIndex.directoryTicks l z before+
    (28+(4*l.labels^2+2)+(2+l.cableCount*23))+_+_+_+
    (CellBanks.setup.slots+l.cells*15+1)+_+(41+l.deliveryCount*43+5)+_)
  omega

/-- The two passes use the physically emitted quadruple bank. The tag of
each occupied row comes from that bank, and the second pass starts at the
exact memory produced by the first. -/
theorem fragmentDirectory_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : FragmentRows.Layout) (b : FragmentBucket.Layout) (ctl : ℕ)
    (layout : f=FragmentRows.Layout.fromFrame (readings pub 0) (readings m))
    (fit : f.Fits w (readings m)) (base : b.quads=f.quads) (rows : b.rows=(f.stream (readings m)).length)
    (cells : b.cells=f.cells) (room : b.Fits w)
    (header : b.Header (readings pub 0) ctl (f.image (readings m)))
    (frame : readings pub 0+92 < 2^w) (control : ctl+33 < 2^w) :
    BoundedRun pub mac (.seq FragmentRows.program FragmentBucket.program) s m (fragmentDirectoryTicks f (readings m))
      (fun _ => True) := by
  let tag := f.bucketTag fit b rows cells
  let fields := fun i => FragmentRows.fieldValue (f.bucketRow (readings m) b rows i)
  have first := FragmentRows.program_run pub mac s m f layout fit
  have finish (u : Bank w) (mu : Memory w) (image : readings mu=f.image (readings m)) :=
    FragmentBucket.program_runs pub mac u mu b tag fields (readings pub 0) ctl room
      (image ▸ f.bucket_input fit b base rows cells) rfl (image ▸ header) frame control
  apply (first.seq (Q:=fun _ => True) (t:=31+19*b.cells+38*b.rows)
    (fun u mu image => (finish u mu image).mono le_rfl (fun _ _ => True.intro))).mono
  · simp only [fragmentDirectoryTicks,cells,rows,le_refl]
  · exact fun _ _ => True.intro

/-- The charged event stream is the unique returned stream of both native passes. -/
theorem fragmentDirectory_return {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt}
    {f : FragmentRows.Layout} (real : BoundedRun pub mac (.seq FragmentRows.program FragmentBucket.program) s m
      (fragmentDirectoryTicks f (readings m)) (fun _ => True))
    (run : Runs pub mac (.seq FragmentRows.program FragmentBucket.program) s m es t mt) :
    traceCost es ≤ fragmentDirectoryTicks f (readings m) := by
  obtain ⟨fs,u,mu,replay,cost,_⟩ := real
  exact (run.unique_of_deterministic (by decide) replay).1 ▸ cost

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockCube
section
/-! # Charging the local cube passes and the packet ID loop

The number of local gadget queries is the vertex count written by the
owned-group traversal. Each strict row emits at most one vertex per trial
scanned by that role. The sum over the executing team's owner fiber bounds
all ID, reference, and five-word increment writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube Physical TeamRowClock Finset

private theorem strictVertices_le_trials (n d blocks : ℕ) :
    TeamRows.strictVertices n d blocks ≤ Physical.Owned.packetTrials n d blocks := by
  have bin : d.choose 2 * 2 ≤ d*d := by
    rw [Nat.choose_two_right]
    exact (Nat.div_mul_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  calc
    TeamRows.strictVertices n d blocks = (d.choose 2*2)^n*2*blocks := by
      unfold TeamRows.strictVertices
      rw [mul_pow]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left bin n))

private theorem trials_le_scan (n d blocks cb : ℕ) :
    Physical.Owned.packetTrials n d blocks ≤ packetScan n d blocks cb := by
  unfold packetScan
  have h := sum_le_sum (s := (univ : Finset (Fin (Physical.Owned.packetTrials n d blocks))))
    (fun i _ => show 1 ≤ 6*n+22+(if Physical.Owned.packetTrialValid i then cb else 1) by omega)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  exact h.trans (Nat.le_succ _)

/-- Number of physical triples emitted up to the end of the row scan. Its
local cost bound includes precisely the rows owned by the given team. -/
theorem vertexPrefix_le_roleTicks (dispatch : TeamRowPrepare.Layout) (owner : ℕ → ℕ)
    (n blocks b h K s : ℕ) {d : ℕ} (hd : dispatch.d=d) (axis : Fin (n+1)) :
    TeamRows.vertexPrefix dispatch owner n blocks (dispatch.d*dispatch.d) ≤
      TeamRows.ticks dispatch owner (roleAt
        (physicalRoleTicks blocks b h K s axis : Fin d → Fin d → ℕ)) := by
  subst d
  let role : Fin dispatch.d → Fin dispatch.d → ℕ := physicalRoleTicks blocks b h K s axis
  unfold TeamRows.vertexPrefix TeamRows.ticks
  apply le_trans _ (Nat.le_succ _)
  apply le_trans _ (Nat.le_add_left ..)
  apply sum_le_sum
  intro q hq
  by_cases own : owner (q/dispatch.d)=dispatch.teamID
  · by_cases eq : q/dispatch.d=q%dispatch.d
    · simp [eq]
    · simp only [own,true_and,ite_true,ite_eq_left eq]
      apply le_trans _ (Nat.le_add_left ..)
      let k : Fin (dispatch.d*dispatch.d) := ⟨q,mem_range.mp hq⟩
      have unequal : k.divNat ≠ k.modNat := by
        intro h
        exact eq (congrArg Fin.val h)
      change TeamRows.strictVertices n dispatch.d blocks ≤ roleAt role q
      simp only [roleAt,dite_eq_left (mem_range.mp hq),finProdFinEquiv_symm_apply,role,physicalRoleTicks,checkedRoleTicks]
      apply le_trans _ (Nat.le_add_left ..)
      change TeamRows.strictVertices n dispatch.d blocks ≤ vertexTicks n dispatch.d blocks K h k.divNat k.modNat
      rw [vertexTicks,ite_eq_right unequal]
      exact (strictVertices_le_trials ..).trans (trials_le_scan ..)
  · simp [own]

/-- Charges of the physical reference emitter, selected ID lookup and cube
suffix appender for the number of triples in the actual directory. -/
def packetIDTicks (count width : ℕ) :=
  (DiagonalTallyPacketEmit.setup.slots+DiagonalTallyPacket.setup.slots+4+
    count*(2*(DiagonalTallyPacketEmit.descStep.slots+1)+11)+(count*width)*(DiagonalTallyPacketEmit.refStep.slots+1+8)) +
  (DiagonalTallyCubeSuffix.setup.slots+count*(DiagonalTallyCubeSuffix.step.slots+1)+1+(writeFrame 15 62 63 35).slots)

/-- Numeric packet charges include every traversed binary input address. -/
theorem packetIDTicks_eq (count width : ℕ) : packetIDTicks count width = 109+(43+33*width)*count := by
  change (43+19+4+count*(2*(8+1)+11)+(count*width)*(24+1+8))+
    (38+count*(13+1)+1+4) = _
  ring

/-- Constant for a fixed packet format and argument width, uniform in all
alphabet, ownership, packet, and cable counts. -/
def cubeCoefficient (n b h K s width : ℕ) :=
  (44+33*width)*physicalCoefficient n b h K s+100000000

/-- Costs of owned row roles, padding, host scatter and the actual gadget-ID
and tally suffix loops, including the scalar instructions that align the residue
arena. Only the single scan of the public cable list is outside the team
raw volume and the square product-alphabet term. -/
theorem cubeTicks_le {g : GroupWeights.Layout} {t : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n g.groups}
    {A : Type*} [Fintype A] {label : Fin g.cells → Label (n+1) g.groups}
    {recv : A → Fin g.cells} {incoming : A → ℕ}
    (result : GroupWeights.ScheduleResult g t orig mem)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (t.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d=g.groups)
    (ht : dispatch.teamID=team.val) (X s width : ℕ) (positive : 0 < h*b) (alphabet : 0 < g.groups)
    (pass : (TeamBudget.Layout.mk (t.r+1) X t.totals).Passes mem)
    (pad : Padding.Layout) (padMem used : ℕ → ℕ)
    (tail : Padding.TailHeader D.1 (fun u : Fin g.groups => mem (t.owners+u.val))
      (Function.Embedding.refl ℕ) team.val pad padMem used blocks b h K s)
    (host : HostScatter.Layout) (hostMem : ℕ → ℕ) (hostTeam : host.team=team.val)
    (hostRows : host.ScheduledCables hostMem (blocks*(h*b)) D.1 (fun u : Fin g.groups => mem (t.owners+u.val))) :
    let owner (u : ℕ) := mem (t.owners+u)
    let count := TeamRows.vertexPrefix dispatch owner n blocks (dispatch.d*dispatch.d)
    let visits := TeamRows.ticks dispatch owner (roleAt (physicalRoleTicks blocks b h K s D.1 :
      Fin g.groups → Fin g.groups → ℕ))
    4+(visits+11)+pad.budget padMem+
      (HostScatter.setup.slots+HostScatter.traversalTicks host hostMem)+packetIDTicks count width+DiagonalTallyRAM.alignTallies.slots ≤
      82*host.count+cubeCoefficient n b h K s width*((g.groups^(n+1))^2+X+1) := by
  intro owner count visits
  let Z := (g.groups^(n+1))^2
  let C := physicalCoefficient n b h K s
  have rows : visits ≤ C*(Z+X) := checkedTeamTicks_le_sq result image team dispatch hd ht X s positive alphabet pass
  have vc : count ≤ visits := by
    exact vertexPrefix_le_roleTicks dispatch owner n blocks b h K s hd D.1
  have cap := (TeamBudget.Layout.le_teamLimit ⟨t.r+1,X,t.totals⟩ _).mp (pass.1 team.val team.isLt)
  have endpoints := host.incident_le_teamLimit hostMem result image team hostTeam hostRows X cap
  have raw := (ownedRaw_le_stored result image team).trans (pass.1 team.val team.isLt)
  have padBits := tail.assigned_le_raw
  have pt : pad.team = team.val := tail.site
  have bt : ∑ k ∈ range pad.count,(pad.assigned padMem k false+pad.assigned padMem k true) ≤
      2*(1000000*X/256) := by
    apply padBits.trans
    simpa only [Function.Embedding.refl_apply,pt,ownedRaw,TeamBudget.Layout.teamLimit,Nat.mul_comm X 1000000] using Nat.mul_le_mul_left 2 raw
  have pcount : pad.count = Z := by
    simp only [Padding.Layout.count,tail.alphabet.1,Z,pow_two]
  have fit : 1000000*X/256 ≤ 1000000*X := Nat.div_le_self ..
  have hpad : pad.budget padMem ≤ 66+130*Z+46000000*X := by
    change 64+2+pad.count*(2*64+2)+23*(∑ k ∈ range pad.count, _) ≤ _
    rw [← pcount]
    omega
  have hhost : HostScatter.setup.slots+HostScatter.traversalTicks host hostMem ≤
      68+82*host.count+44000000*X := by rw [HostScatter.program_ticks]; omega
  have vv := Nat.mul_le_mul_left (43+33*width) (vc.trans rows)
  rw [packetIDTicks_eq]
  have align : DiagonalTallyRAM.alignTallies.slots ≤ 32 := by decide
  change _ ≤ 82*host.count+((44+33*width)*C+100000000)*(Z+X+1)
  calc
    _ ≤ 4+(C*(Z+X)+11)+(66+130*Z+46000000*X)+(68+82*host.count+44000000*X)+
        (109+(43+33*width)*(C*(Z+X)))+32 := by gcongr
    _ ≤ _ := by ring_nf; omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockRate
section
/-! # Uniform physical grouping and cube clocks

The public cable sweep is charged to the same reserved cable rows as the
interval producer. The declaration and the owned vertex, padding, host and
query loops fit the word-dependent component of (8.3). All coefficients
and the threshold precede the batch, the frame, and the declaration.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube TeamScales Filter VPVNP.BurstRAM

/-- A host-side cable sweep uses at most four times the descriptor charge
because the directed interval pass already spends 23 ticks on each cable. -/
theorem cableSweep_le (l : LabelIndex.Layout) (m : ℕ → ℕ) (z a : ℕ)
    (g : GroupWeights.Layout) (t : TeamNative.Layout) :
    82*l.cableCount ≤ 4*descriptorTicks l m z a g t := by
  have h : 23*l.cableCount ≤ descriptorTicks l m z a g t := by
    unfold descriptorTicks
    change 23*l.cableCount ≤ LabelIndex.directoryTicks l z m+(28+(4*l.labels^2+2)+(2+l.cableCount*23))+_
      +_+_+_+_+_+_
    omega
  omega

/-- The concrete square-label and exterior volume allowance is absorbed by
the local-work scale. The final one covers an empty assignment to a team. -/
theorem cubeUnits_le_localWork {a D n r R : ℕ} {α ξ : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hR : 1 ≤ R) :
    ((Routing.labelCount a α n:ℝ)^2+(exterior ξ r n:ℝ)+1) ≤ 2*localWork a D α ξ r n R := by
  let Z : ℝ := Routing.labelCount a α n
  let X : ℝ := exterior ξ r n
  let L : ℝ := (logWidth r n:ℝ)^D
  have zp : 0 ≤ Z := by dsimp [Z]; positivity
  have xp : 0 ≤ X := by dsimp [X]; positivity
  have rp : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have p : 1 ≤ Z+R := by linarith
  have ps := (pow_le_pow_left₀ zp (show Z ≤ Z+R by linarith) 2).trans
    (pow_le_pow_right₀ p (by decide : 2 ≤ 10))
  have q : 1 ≤ (Z+R)^10 := one_le_pow₀ p
  have lp : 1 ≤ L := one_le_pow₀ (by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1)
  have b : X+(Z+R)^10 ≤ (X+(Z+R)^10)*L := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left lp (show 0 ≤ X+(Z+R)^10 by positivity)
  change Z^2+X+1 ≤ 2*((X+(Z+R)^10)*L)
  linarith only [ps,q,b,xp]

/-- Apply the producer's actual epoch multiplicity and degree rectangle to
all grouping and cube stages together. The frame-to-frame time estimate for
`scheduleGroups` and the row/ID/cable estimate share these two allowances. -/
theorem eventually_groupingAndCube {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ)
    (a bits B C D G K F : ℕ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hG : 1 ≤ G) (hK : 1 ≤ K) (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V z w : ℕ) (l : LabelIndex.Layout) (m : ℕ → ℕ)
      (g : GroupWeights.Layout) (t : TeamNative.Layout) (p : HeaderDecode.Layout),
      1 ≤ r → 1 ≤ R → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(max (G^epochs τ n) (teams α τ K n)+1) →
      l.labels=Routing.labelCount a α n → l.labels=z+1 → g.cells=l.cells → t.groups=g.groups →
      t.r+1 ≤ g.groups → g.groups ≤ l.labels → p.d=g.groups → p.a=a →
      p.cw ≤ w → p.rw ≤ w → w ≤ logWidth r n ^ D →
      ((descriptorTicks l m z a g t+82*l.cableCount:ℕ):ℝ) ≤ 5*publicWork a α r n R ∧
      ((declarationTicks p (a-1) bits + F*(l.labels^2+exterior ξ r n+1):ℕ):ℝ) ≤
        ((512*(a+bits+1)+2*F:ℕ):ℝ)*localWork a D α ξ r n R := by
  filter_upwards [eventually_scheduleTicks (ξ:=ξ) hα a bits B C D small,eventually_ge_atTop 1] with n rate hn
  intro r R V z w l m g t p hr hR hV rows Z hz cells groups team groupCount d axes cw rw width
  have hM := LabelIndex.multiplicity_le hn hτ alphaCap hG hK growth fan
  obtain ⟨desc,decl⟩ := rate r R V _ z w l m g t p hr hR hV hM rows Z hz cells groups team groupCount d axes cw rw width
  have cables := Nat.cast_le (α:=ℝ) |>.mpr (cableSweep_le l m z a g t)
  have cube := mul_le_mul_of_nonneg_left (cubeUnits_le_localWork (a:=a) (D:=D) (α:=α) (ξ:=ξ) hn hr hR) (Nat.cast_nonneg F)
  rw [← Z] at cube
  push_cast at cables decl ⊢
  constructor <;> linarith only [desc,cables,decl,cube]

/-- The fetched grouping fragment on a well-placed physical frame satisfies
(8.3) uniformly, with the exact trace semantics of the signed assembly. -/
theorem eventually_scheduleGroups_trace {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ)
    (a bits B C D G K : ℕ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hG : 1 ≤ G) (hK : 1 ≤ K) (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V z w : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
      (p : Placements) (s t : Bank w) (m mt : Memory w) (es : List (TeamRAM.Event w)),
      let l := LabelIndex.layout (pub 0).val (readings m)
      let header := p.header.decoder p.broadcast
      1 ≤ r → 1 ≤ R → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(max (G^epochs τ n) (teams α τ K n)+1) →
      l.labels=Routing.labelCount a α n → l.labels=z+1 → p.groups.cells=l.cells → p.teams.groups=p.groups.groups →
      p.teams.r+1 ≤ p.groups.groups → p.groups.groups ≤ l.labels → p.header.d=p.groups.groups → p.header.a=a →
      header.cw ≤ w → header.rw ≤ w → w ≤ logWidth r n ^ D →
      AtEntries pub mac (passes pub mac z (a-1) bits m p) s m →
      Runs pub mac (scheduleGroups (a-1) bits) s m es t mt →
      (traceCost es:ℝ) ≤ publicWork a α r n R+((512*(a+bits+1):ℕ):ℝ)*localWork a D α ξ r n R := by
  filter_upwards [eventually_scheduleTicks (ξ:=ξ) hα a bits B C D small,eventually_ge_atTop 1] with n rate hn
  intro r R V z w pub mac p s t m mt es l header hr hR hV rows Z hz cells groups team groupCount d axes cw rw width ready run
  have hM := LabelIndex.multiplicity_le hn hτ alphaCap hG hK growth fan
  obtain ⟨desc,decl⟩ := rate r R V _ z w l (readings m) p.groups p.teams header hr hR hV hM rows Z hz cells groups
    team groupCount d axes cw rw width
  have actual := Nat.cast_le (α:=ℝ) |>.mpr (scheduleGroups_traceCost pub mac z (a-1) bits p ready run)
  change (traceCost es:ℝ) ≤ ((descriptorTicks l (readings m) z p.header.a p.groups p.teams +
    declarationTicks header (a-1) bits:ℕ):ℝ) at actual
  rw [axes,Nat.cast_add] at actual
  exact actual.trans (add_le_add desc decl)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockTally
section
/-! # Charging the aligned tally and final lead-team reader

Sparse work is counted on the physically emitted cell reports and owned
vertices. The remaining work processes the complete rectangular table of
team subtotals. Both that rectangle and the lead team's exact staged reader
fit one fixed polynomial in the chosen reader charge and the number of teams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyCellReports
open ResidueRates DiagonalResidueRAM Filter

/-- Sparse, rectangular and fixed scalar charges of the complete aligned
arena. The count and the materializer's bit visits use the actual record list. -/
theorem alignedWork_le (a : Arena) {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (vertices : ℕ) (record : Fin vertices → Operand) (cube : ∀ j, (record j).digits.length=1)
    (pubWords powers w : ℕ) (countFields : cs.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords)
    (use : teamWeighted cs ≤ powers) (count : a.count=(cellOperands cs q ++ List.ofFn record).length)
    (width : a.width ≤ w) :
    let os := cellOperands cs q ++ List.ofFn record
    alignTallies.slots+allocateTallies.slots+a.work w os ≤
      64*(pubWords+powers+vertices)+512*(a.teams+1)*(a.dim+1)*(w+1) := by
  intro os
  have mat := materialize_charge cs q vertices record cube pubWords powers countFields use
  have simple : a.count ≤ pubWords+powers+vertices := by
    rw [count,List.length_append,List.length_ofFn,(actual_operand_sizes cs q).1]
    rw [Nat.mul_add] at countFields
    omega
  change 16+21*os.length+8*(os.map fun o => o.digits.length).sum+1 ≤ 16+1+21*pubWords+29*(powers+vertices) at mat
  change 14+49+(16+21*os.length+8*(os.map fun o => o.digits.length).sum+1+(11+4*a.dim+1)+
    (19+22+20+18+(13*a.count+3)+(8*(a.teams*a.dim)*(a.width+1)+8)+(6*a.dim+1)+((5*a.teams+8)*a.dim+1))+
    19+10*(a.dim*w)+1) ≤ _
  calc
    _ ≤ 14+49+(17+21*pubWords+29*(powers+vertices)+(11+4*a.dim+1)+
      (19+22+20+18+(13*(pubWords+powers+vertices)+3)+(8*(a.teams*a.dim)*(w+1)+8)+(6*a.dim+1)+
      ((5*a.teams+8)*a.dim+1))+19+10*(a.dim*w)+1) := by gcongr
    _ ≤ _ := by ring_nf; omega

/-- Aligned allocation and all tally stages execute on the emitted count/use
descriptors and vertex suffix. The serialized words are the exact natural
team sums. The sparse bound counts only occupied descriptors and bits. -/
theorem aligned_natural_run {w : ℕ} (a : Arena) {l : ReportLayout} (cs : List (ReportCell l))
    (q : ReportCursor) (vertices : ℕ) (record : Fin vertices → Operand) (cube : ∀ j, (record j).digits.length=1)
    (pubWords powers : ℕ) (countFields : cs.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords)
    (use : teamWeighted cs ≤ powers) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (ptr : ℕ) (rows : Fin a.teams → Fin a.dim → ℕ) :
    let os := cellOperands cs q ++ List.ofFn record
    a.alignedSeed pub m ptr → ∀ fit : a.Fits w (pub 0).val, (pub 0).val+101 < 2^w →
    supplied m a.fresh ptr os →
    (∀ j, operandReads ptr os j → outsidePointers (pub 0).val j ∧ j≠(pub 0).val+34) →
    (∀ j, a.raw≤j → j<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val j ∧ j≠(pub 0).val+34) →
    os.length=a.count → (∀ o∈os,o.pair.1<a.dim) →
    DiagonalTallyBits.WordsAt m a.raw (broadcast a.width rows) →
    (∀ c,a.localRow os c.val=rows ⟨a.team,fit.team⟩ c) →
    (∀ i c,rows i c<2^a.width) → (∀ c,∑ i, rows i c<2^w) →
    ∃ es t m', Runs pub mac alignedAllocateAndEvaluate s m es t m' ∧
      traceCost es ≤ 64*(pubWords+powers+vertices)+512*(a.teams+1)*(a.dim+1)*(w+1) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin a.dim, ∀ j<w, m' ((a.bitFrame w).dst+(c.val*w+j))=word w (((∑ i,rows i c).testBit j).toNat) := by
  intro os seed fit header ops opSep rawSep count coords bits localCounts rowFit sumFit
  obtain ⟨es,t,mt,run,cost,trace,out⟩ := alignedAllocateAndEvaluate_natural_runs a pub mac s m os ptr rows
    seed fit header ops opSep rawSep count coords bits localCounts rowFit sumFit
  exact ⟨es,t,mt,run,cost.trans (alignedWork_le a cs q vertices record cube pubWords powers w
    countFields use count.symm fit.width),trace,out⟩

/-- The exact lead-team staging and gate/guess scan fit the same charge as
the selected finite-field verifier. The other teams' seven instructions
fit the same upper bound. -/
theorem leadTicks_le (x : ReaderSizes) (k v : ℕ) (hv : v ≤ x.guessBits) :
    max 7 (6+(prepareTicks x.publicBits k x.word+ticks k v)) ≤ 7+x.stagedCharge k := by
  let B := x.publicBits+x.guessBits+k+x.word
  have h := staged_ticks_le (u:=x.publicBits) (k:=k) (v:=v) (w:=x.word) (B:=B)
    (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega)
  dsimp only [ReaderSizes.stagedCharge]
  dsimp only [B] at h
  omega

/-- For either physical team role, every returning actual lead fragment is
charged to its staged certificate. The word-room and source premises are
needed only for the reader invoked on team zero. -/
theorem lead_traceCost {w u v k : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (x : ReaderSizes) (hu : u=x.publicBits) (hw : w=x.word) (hv : v ≤ x.guessBits)
    (s : Bank w) (mem : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : VPVNP.BooleanTranscript.Circuit (Fin u ⊕ Fin v) k) (bits : Fin u → Bool)
    (zero : mem (pub 0).val = 0 → DiagonalResidueRAM.Layout base start dense src v k w ∧ (pub 0).val+30<2^w ∧
      packFrame pub mem dense start (6+3*k+u) ∧
      DiagonalTallyBits.WordsAt mem dense ((payload w base start c src).map wordBits) ∧
      ∀ i, mem (src i)=wordBit w (bits i))
    {es t mt} (run : Runs pub mac leadEntry s mem es t mt) : traceCost es ≤ 7+x.stagedCharge k := by
  have bound := leadTicks_le x k v hv
  by_cases h : mem (pub 0).val = 0
  · obtain ⟨L,frameFit,pack,advice,source⟩ := zero h
    obtain ⟨_,_,_,cost,_⟩ := lead_zero_ticks pub mac s mem base start dense src c bits L frameFit pack advice source h run
    rw [cost,hu,hw]
    exact (le_max_right ..).trans bound
  · rw [(lead_other_ticks h run).1]
    exact (le_max_left ..).trans bound

/-- Actual rectangular word work and the final reader fit one polynomial of
the stage certificate. The public pin and count input widths cover every
local coordinate when the transmitted subtotal has at least one bit. -/
theorem readerRectangle_le (x : ReaderSizes) (k R : ℕ) (tally : 1 ≤ x.tally) :
    512*(R+1)*(x.h+x.labels+1)*(x.word+1) + (7+x.stagedCharge k) ≤
      1024*(R+1)*(x.stagedCharge k+1)^2 := by
  let C := x.stagedCharge k
  have dim0 : x.h+x.labels ≤ (x.h+x.labels)*x.tally := Nat.le_mul_of_pos_right _ tally
  have dim : x.h+x.labels ≤ C := by dsimp only [C,ReaderSizes.stagedCharge,ReaderSizes.publicBits]; omega
  have word : x.word ≤ C := by
    have sq := Nat.le_self_pow (by decide : 2 ≠ 0) (x.publicBits+x.guessBits+k+x.word+1)
    dsimp only [C,ReaderSizes.stagedCharge]
    omega
  have rect : 512*(R+1)*(x.h+x.labels+1)*(x.word+1) ≤ 512*(R+1)*(C+1)^2 := by
    rw [pow_two,← Nat.mul_assoc]
    gcongr
  change _ + (7+C) ≤ 1024*(R+1)*(C+1)^2
  calc
    _ ≤ 512*(R+1)*(C+1)^2+(7+C) := Nat.add_le_add_right rect _
    _ ≤ _ := by ring_nf; omega

/-- The geometric stretch absorbs all dense native tally work and the
lead-team entry call uniformly over the later chosen chart and layout. -/
theorem eventually_readerRectangle {σ ρ : ℝ} (positive : 0 < σ) (gap : σ<ρ)
    (ceiling : ℕ → ℕ) (poly : VPVNP.PolynomiallyBounded ceiling) (A C E J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : ReaderSizes) (k R : ℕ), let M := Diagonal.adviceScale σ ρ n
      R ≤ E*(M+1)^J → x.stagedCharge k ≤ A*(ceiling M+1)^C → 1 ≤ x.tally →
      512*(R+1)*(x.h+x.labels+1)*(x.word+1)+(7+x.stagedCharge k) < Diagonal.stretch ρ n := by
  let R (M : ℕ) := E*(M+1)^J
  let K (M : ℕ) := A*(ceiling M+1)^C
  let bound (M : ℕ) := 1024*(R M+1)*(K M+1)^2
  have r : VPVNP.PolynomiallyBounded R := (VPVNP.PolynomiallyBounded.const E).mul
    ((VPVNP.PolynomiallyBounded.id.add (.const 1)).pow J)
  have c : VPVNP.PolynomiallyBounded K := (VPVNP.PolynomiallyBounded.const A).mul ((poly.add (.const 1)).pow C)
  have b : VPVNP.PolynomiallyBounded bound := ((VPVNP.PolynomiallyBounded.const 1024).mul
    (r.add (.const 1))).mul ((c.add (.const 1)).pow 2)
  filter_upwards [Diagonal.polynomial_at_adviceScale_lt_batch positive gap b] with n room
  intro x k teams M teamSize entry tally
  apply (readerRectangle_le x k teams tally).trans_lt
  apply lt_of_le_of_lt _ room
  change _ ≤ 1024*(R M+1)*(K M+1)^2
  gcongr

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockTotal
section
/-! # Combined rounded team clock for the signed evaluator

The sparse public preparations are charged by the original tile rectangle
and the physical geometry output. The local preparations use the emitted
descriptors and each team's true incidence and power slots. The dense
residue work uses the chart's separate batch allowance.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube TeamScales Filter VPVNP CellPacketGeometry

/-- Exact ordinary allowances for private placement, demand generation,
six-word bottom bundle publication and the two owned task directory scans. -/
def directoryWork (R V entries cells bundles : ℕ) :=
  PrivatePlacement.setup.slots+entries*15+1+
    (Packing.Directory.ISA.setup.slots+(Packing.Directory.ISA.candidate.slots+19)*(8*(R*V))+8)+
    (Packing.BundleDirectory.setup.slots+16*cells+30*bundles+1)+
    (CellControlRows.setup.slots+cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots+
      (TypedTaskBuilder.setup.slots+cells*(TypedTaskBuilder.body.slots+1)+2))

/-- Only the reserved site/team rectangle and the actual geometry outputs
are scanned, including empty cells. -/
theorem directoryWork_le {R V entries cells bundles output : ℕ} (privateRows : entries ≤ R*V)
    (cellFit : cells ≤ output) (bundleFit : bundles ≤ output) :
    directoryWork R V entries cells bundles ≤ 1024*(R*V+output+1) := by
  have task := DiagonalTallyCellReports.header_task_charge cells
  unfold directoryWork
  change 37+entries*15+1+(67+(69+19)*(8*(R*V))+8)+(32+16*cells+30*bundles+1)+_ ≤ _
  omega

/-- The typed source rectangle and the bottom-bundle outputs are subarrays
of the true joint geometry emission. These charges come directly from its
stripe-read loop, regardless of the later contents of the words. -/
theorem geometrySubarrays_le {p d k u o b w : ℕ} (hw : 1 ≤ w) (hb : 1 ≤ b)
    (cells : Total p d ≤ o) :
    (w+1)*(2^p+2^d) ≤ GeometryAdviceRate.ticks k u o b w ∧ o ≤ GeometryAdviceRate.ticks k u o b w := by
  let words := GeometryAdviceRate.packetWords k u o b
  have out : o ≤ words := (Nat.le_mul_of_pos_right o hb).trans (by dsimp [words,GeometryAdviceRate.packetWords]; omega)
  have stripe : words*w ≤ GeometryAdviceRate.ticks k u o b w := by
    unfold GeometryAdviceRate.ticks
    change words*w ≤ GeometryAdvice.beginStripe.slots+words*w*(GeometryAdvice.copyStripeBit.slots+1)+1+_+_
    have factor : words*w ≤ words*w*(GeometryAdvice.copyStripeBit.slots+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have rect : 2*(2^p+2^d) ≤ o := by
    have shape : Total p d=2*(2^p+2^d) := by dsimp [Total]; ring
    rwa [←shape]
  have rw := Nat.mul_le_mul_right w (rect.trans out)
  have rpos := Nat.le_mul_of_pos_right (2^p+2^d) hw
  have left : (w+1)*(2^p+2^d) ≤ 2*(2^p+2^d)*w := by nlinarith only [rpos]
  exact ⟨left.trans (rw.trans stripe),out.trans ((Nat.le_mul_of_pos_right _ hw).trans stripe)⟩

/-- A returning evaluation is charged by the real core, public group
allowances, source and task directories, team-local cube work, true sparse
cell preparations, and aligned subtotal/reader work. The fixed code size
covers the four literal cube tables. -/
def completeAllowance (core geometry fixed R V entries cells bundles desc decl cables
    cubeUnits formatCoefficient vertexCoefficient w publicWords powerSlots exterior dense : ℕ) :=
  core + geometry + fixed + directoryWork R V entries cells bundles + desc+decl + 32*desc +
    (82*cables+formatCoefficient*cubeUnits) +
    (5000*((w+1)*publicWords)+700000000*((w+1)*exterior)+500*powerSlots) +
    (64*(publicWords+powerSlots+vertexCoefficient*cubeUnits)+dense)

/-- Passing from the two measured work scales to the rounded native clock
also works for arbitrary interleavings of public and local instructions. -/
theorem eventually_mixedClock (a D : ℕ) (ha : 1 ≤ a) {α ξ : ℝ} (hα : 0 ≤ α)
    (small : α*a < 1/10^6) (hξ : 0 < ξ) (hξ' : ξ<1/25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ n : ℕ in atTop, ∀ r R N core total : ℕ,
      1 ≤ r → 1 ≤ R → (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) →
      core ≤ 2048*(exterior ξ r n+(R+1)^3+N+r+1) → (N:ℝ) ≤ A*publicWork a α r n R →
      (total:ℝ) ≤ core+B*(publicWork a α r n R+localWork a D α ξ r n R) → total ≤ ticks ξ r n := by
  obtain ⟨ω,positive,h⟩ := eventually_eval_clock a D ha hα small hξ hξ'
  refine ⟨ω,positive,?_⟩
  intro A B hA hB
  filter_upwards [h A (B+1) hA (by linarith),eventually_ge_atTop 1] with n bound hn
  intro r R N core total hr hR batch teams cCap rowCap cost
  let P := publicWork a α r n R
  let L := localWork a D α ξ r n R
  have rp : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have nz : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have base : 1 ≤ (r:ℝ)*(n:ℝ)^(19/20:ℝ) := one_le_mul_of_one_le_of_one_le rp (Real.one_le_rpow nz (by norm_num))
  have pp : 1 ≤ P := by dsimp [P,publicWork]; linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have table : 1 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (Routing.labelCount a α n)])
  have lp : 1 ≤ L := by
    apply one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) (exterior ξ r n)])
      (one_le_pow₀ (by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1))
  have ceil (x : ℝ) (hx : 1 ≤ x) : (⌈B*x⌉₊:ℝ) ≤ (B+1)*x := by
    have h0 := Nat.ceil_lt_add_one (mul_nonneg hB (zero_le_one.trans hx))
    linarith
  have c := bound r R N core ⌈B*P⌉₊ ⌈B*L⌉₊ hr hR batch teams cCap rowCap (ceil P pp) (ceil L lp)
  apply le_trans _ c
  have u := Nat.le_ceil (B*P)
  have v := Nat.le_ceil (B*L)
  change (total:ℝ) ≤ core+B*(P+L) at cost
  exact_mod_cast (show (total:ℝ) ≤ (core:ℝ)+(⌈B*P⌉₊:ℝ)+(⌈B*L⌉₊:ℝ) by linarith only [cost,u,v])

/-- Native allowances summed above fit the physical tick limit. The bound
on the geometry input counts concerns its gate/bit size; the time for the
physical interpreter is derived here. The dense count is bounded by
`eventually_readerRectangle` on the stretched §11 chart. -/
theorem eventually_completeAllowance (a D e bits B C fixed F H : ℕ) (ha : 1 ≤ a) (hD : 1 ≤ D)
    {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hξ : 0 < ξ) (hξ' : ξ < 1/25) (G K : ℕ) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
      ∀ (r R V z w g k u o b p d entries cells bundles core dense powers : ℕ)
        (l : LabelIndex.Layout) (mem : ℕ → ℕ) (groups : GroupWeights.Layout) (t : TeamNative.Layout) (header : HeaderDecode.Layout),
      let M := max (G^epochs τ n) (teams α τ K n)
      let Z := Routing.labelCount a α n
      let X := exterior ξ r n
      1 ≤ r → 1 ≤ R → (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) → R ≤ M →
      (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) → 1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1) →
      l.labels=Z → l.labels=z+1 → groups.cells=l.cells → t.groups=groups.groups →
      t.r+1 ≤ groups.groups → groups.groups ≤ l.labels → header.d=groups.groups → header.a=a →
      header.cw ≤ w → header.rw ≤ w → 1 ≤ w → w ≤ logWidth r n^D →
      1 ≤ b → k ≤ 4*g → ((g+u+o*b:ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^e →
      Total p d ≤ o → entries ≤ R*V → cells ≤ o → bundles ≤ o → powers ≤ r*logWidth r n → dense ≤ r →
      core ≤ 2048*(X+(R+1)^3+(l.deliveryCount+groups.groups.choose 2)+r+1) →
      completeAllowance core (GeometryAdviceRate.ticks k u o b w) fixed R V entries cells bundles
        (descriptorTicks l mem z a groups t) (declarationTicks header (a-1) bits) l.cableCount
        (Z^2+X+1) F H w (2^p+2^d) powers X dense ≤ ticks ξ r n := by
  obtain ⟨ω,hω,clock⟩ := eventually_mixedClock a D ha hα.le small hξ hξ'
  obtain ⟨δ,hδ,geo⟩ := GeometryAdviceRate.eventually_fits e D (α:=α) (by linarith)
  refine ⟨min ω δ,lt_min hω hδ,?_⟩
  intro A hA
  let C₀ : ℝ := 2000000000+fixed+512*(a+bits+1)+2*(F+64*H)
  have pos : 0 ≤ C₀ := by dsimp [C₀]; positivity
  filter_upwards [clock 2 C₀ (by norm_num) pos,geo A 1 hA zero_le_one UniversalMachine.emptyProgram 0 0,
    eventually_scheduleTicks (ξ:=ξ) hα a bits B C D small,MeanChoice.eventually_scanEnvelope hα a small 1 C,
    eventually_ge_atTop 1] with n rounded geometry schedule rectangle hn
  intro r R V z w g k u o b p d entries cells bundles core dense powers l mem groups t header M Z X hr hR batch teamGrowth RM
    Vcap rows ZZ hz gc tg rg gz gd ga cw rw hw word bw gates graph output privateRows cellFit bundleFit source entry coreCap
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have smaller (v : ℝ) (ok : min ω δ ≤ v) : (r:ℝ) ≤ 2^((n:ℝ)^v) :=
    batch.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le npos ok))
  let P := publicWork a α r n R
  let L := localWork a D α ξ r n R
  let geoT := GeometryAdviceRate.ticks k u o b w
  let desc := descriptorTicks l mem z a groups t
  let decl := declarationTicks header (a-1) bits
  let U := Z^2+X+1
  let Q := logWidth r n^D
  have MCap := LabelIndex.multiplicity_le hn hτ alphaCap hG hK growth fan
  obtain ⟨cd,ch⟩ := schedule r R V M z w l mem groups t header hr hR Vcap MCap rows ZZ hz gc tg rg gz gd ga cw rw word
  change (desc:ℝ) ≤ P at cd
  change (decl:ℝ) ≤ ((512*(a+bits+1):ℕ):ℝ)*L at ch
  have scalar : (w:ℝ) ≤ 1*(logWidth r n:ℝ)^D := by simpa using (Nat.cast_le (α:=ℝ)).mpr word
  have geot := (geometry r g k u o b w hr (smaller δ (min_le_right ..)) bw gates graph scalar).1
  have geomN : geoT ≤ r*width n (95/100:ℝ) := (Nat.le_add_right ..).trans geot
  have rp : (r:ℝ) ≤ r*(n:ℝ)^(19/20:ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_rpow npos (by norm_num : 0≤(19/20:ℝ))) (zero_le_one.trans rpos)
  have pubBase : (r:ℝ)*(n:ℝ)^(19/20:ℝ) ≤ P := by dsimp [P,publicWork]; linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  have oneP := rpos.trans (rp.trans pubBase)
  have geomP : (geoT:ℝ) ≤ P := by
    have floor : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(19/20:ℝ) := by
      rw [show (95/100:ℝ)=19/20 by norm_num]; exact Nat.floor_le (by positivity)
    have gN := (Nat.cast_le (α:=ℝ)).mpr geomN
    rw [Nat.cast_mul] at gN
    exact gN.trans ((mul_le_mul_of_nonneg_left floor (Nat.cast_nonneg _)).trans pubBase)
  obtain ⟨geomSlots,out⟩ := geometrySubarrays_le (k:=k) (u:=u) hw bw output
  have slotsP : (((w+1)*(2^p+2^d):ℕ):ℝ) ≤ P := ((Nat.cast_le (α:=ℝ)).mpr geomSlots).trans geomP
  have outP := ((Nat.cast_le (α:=ℝ)).mpr out).trans geomP
  have rv : (R*V:ℕ) ≤ MeanChoice.scanEnvelope 1 V M (Routing.labelCount a α n) := by
    have fit := Nat.mul_le_mul (RM.trans (Nat.le_succ _)) (Nat.le_succ V)
    have pos₁ : 1 ≤ (Routing.labelCount a α n+1)^6 := pow_pos (Nat.zero_lt_succ _) _
    simp only [MeanChoice.scanEnvelope,one_mul]
    rw [Nat.mul_comm (V+1)]
    exact fit.trans (Nat.le_mul_of_pos_right _ pos₁)
  have prodP : ((R*V:ℕ):ℝ) ≤ P := ((Nat.cast_le (α:=ℝ)).mpr rv).trans ((rectangle r V M hr Vcap MCap).le.trans (by
    norm_num1; exact pubBase))
  have dirs := (Nat.cast_le (α:=ℝ)).mpr (directoryWork_le privateRows cellFit bundleFit)
  have cables := (Nat.cast_le (α:=ℝ)).mpr (cableSweep_le l mem z a groups t)
  have Ucap : (U:ℝ) ≤ 2*L := by simpa [U,Z,X,L] using cubeUnits_le_localWork (a:=a) (D:=D) (α:=α) (ξ:=ξ) hn hr hR
  have wp : 1 ≤ Q := Nat.one_le_pow _ _ (GeometryAdviceRate.indexWidths hr hn).1
  have widthBound : w+1 ≤ 2*Q := by change w≤Q at word; omega
  have xL : ((X*Q:ℕ):ℝ) ≤ L := by
    dsimp [Q,L,localWork,X]
    push_cast
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have rX : r ≤ X := Nat.le_mul_of_pos_right r (Nat.le_floor (by simpa using Real.one_le_rpow npos (show 0≤1-ξ by linarith)))
  have powerL : (powers:ℝ) ≤ L := by
    have logQ := Nat.pow_le_pow_right (GeometryAdviceRate.indexWidths hr hn).1 hD
    rw [pow_one] at logQ
    exact ((Nat.cast_le (α:=ℝ)).mpr (source.trans (Nat.mul_le_mul rX logQ))).trans xL
  have wordX : (((w+1)*X:ℕ):ℝ) ≤ 2*L := by
    have bound : (w+1)*X ≤ 2*(X*Q) := by
      simpa [Nat.mul_assoc,Nat.mul_comm X Q] using Nat.mul_le_mul_right X widthBound
    calc
      _ ≤ 2*((X*Q:ℕ):ℝ) := by exact_mod_cast bound
      _ ≤ _ := mul_le_mul_of_nonneg_left xL (by norm_num)
  have denseP := ((Nat.cast_le (α:=ℝ)).mpr entry).trans (rp.trans pubBase)
  have pp := (Nat.cast_le (α:=ℝ)).mpr (Nat.le_mul_of_pos_left (2^p+2^d) (Nat.zero_lt_succ w))
  have pcap := pp.trans slotsP
  have hfix : (fixed:ℝ) ≤ fixed*P := by simpa using mul_le_mul_of_nonneg_left oneP (Nat.cast_nonneg fixed)
  have ncap : ((l.deliveryCount+groups.groups.choose 2:ℕ):ℝ) ≤ 2*P := by
    have data : l.deliveryCount ≤ desc := by dsimp [desc,descriptorTicks]; change _ ≤ _+(41+l.deliveryCount*43+5)+_; omega
    have sq : groups.groups.choose 2 ≤ l.labels^2 := by
      rw [Nat.choose_two_right,pow_two]
      exact (Nat.div_le_self ..).trans (Nat.mul_le_mul gz ((Nat.sub_le ..).trans gz))
    have sqP : (l.labels:ℝ)^2 ≤ P := by
      have zR : (l.labels:ℝ) ≤ (Z:ℝ)+R := by rw [ZZ]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      have top := (pow_le_pow_left₀ (Nat.cast_nonneg _) zR 2).trans (pow_le_pow_right₀
        (show 1≤(Z:ℝ)+R by linarith [Nat.cast_nonneg (α:=ℝ) Z]) (by decide : 2≤10))
      exact top.trans (by dsimp [P,publicWork,Z]; linarith [show 0 ≤ (r:ℝ)*(n:ℝ)^(19/20:ℝ) by positivity])
    have d' := ((Nat.cast_le (α:=ℝ)).mpr data).trans cd
    have s' := (Nat.cast_le (α:=ℝ)).mpr sq
    push_cast at s' ⊢
    linarith
  apply rounded r R _ core _ hr hR (smaller ω (min_le_left ..)) teamGrowth coreCap ncap
  change (completeAllowance core geoT fixed R V entries cells bundles desc decl l.cableCount U F H w (2^p+2^d) powers X dense:ℝ) ≤
    core+C₀*(P+L)
  unfold completeAllowance
  have lx : 0 ≤ L := by dsimp [L,localWork]; positivity
  have px : 0 ≤ P := zero_le_one.trans oneP
  have scaled f := mul_le_mul_of_nonneg_left Ucap (Nat.cast_nonneg f)
  have addP : 0 ≤ ((F:ℝ)+64*H+512*(a+bits+1))*P := by positivity
  have addL : 0 ≤ (fixed:ℝ)*L := by positivity
  have fU := scaled F
  have hU := scaled H
  dsimp only [C₀]
  push_cast at dirs cables wordX slotsP ch prodP pcap ⊢
  nlinarith only [dirs,cables,wordX,slotsP,ch,prodP,pcap,outP,cd,geomP,denseP,powerL,fU,hU,hfix,oneP,px,lx,addP,addL,
    show 0 ≤ ((F:ℝ)+64*H)*P by positivity]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockPhases
section
/-! # Quantitative phase boundaries of the signed team execution

The private call budget is paired with the argument directory producing
those calls. The packet lookup following the calls has a separate bound
from the owned-group scan that generated its vertex count. This separation
works also when the individual maxima occur on different signed paths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

/-- Length-only charges at the five boundaries of the signed evaluation
branch. The core covers the physical startup, branch, pins and routed data. -/
structure PhaseCharges where
  /-- Startup, pins, branch and route work combined. -/
  core : ℕ
  /-- Public geometry, demand directories and the grouping schedule. -/
  before : ℕ
  /-- Owned cube work, cell arguments, and the private call probes. -/
  argumentsCalls : ℕ
  /-- Post-call packet IDs and aligned tally work. -/
  finish : ℕ
  /-- Staged final matrix entry, including the lead-team test. -/
  reader : ℕ

/-- The initial placement and populated demand directory before routing. -/
def beforeDirectory (R V entries : ℕ) := PrivatePlacement.setup.slots+entries*15+1+
  (Packing.Directory.ISA.setup.slots+(Packing.Directory.ISA.candidate.slots+19)*(8*(R*V))+8)

/-- The six-word bundle, cell-control and typed-task directories after routing. -/
def argumentDirectory (cells bundles : ℕ) := Packing.BundleDirectory.setup.slots+16*cells+30*bundles+1+
  (CellControlRows.setup.slots+cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots+
    (TypedTaskBuilder.setup.slots+cells*(TypedTaskBuilder.body.slots+1)+2))

/-- The measured outer work of cell reports, supplemental placement, typed
packet staging and all private argument probes. -/
def cellWork (w publicWords powerSlots exterior : ℕ) :=
  5000*((w+1)*publicWords)+700000000*((w+1)*exterior)+500*powerSlots

/-- Split the finite allowances at the semantic cut points. Each of the
two independent cube windows can use its full fixed-format coefficient. -/
def phaseCharges (core geometry fixed R V entries cells bundles desc decl cables cubeUnits
    F H w publicWords powerSlots exterior rectangle reader : ℕ) : PhaseCharges :=
  ⟨core,geometry+beforeDirectory R V entries+desc+decl,
    fixed+argumentDirectory cells bundles+32*desc+(82*cables+F*cubeUnits)+cellWork w publicWords powerSlots exterior,
    F*cubeUnits+64*(publicWords+powerSlots+H*cubeUnits)+rectangle,reader⟩

/-- All windows fit the computed total bound, independently of which genuine
signed path attains each individual window. The factor two accounts for
charging both the pre-call cube loops and the later ID-emission window. -/
theorem sum_le_completeAllowance (core geometry fixed R V entries cells bundles desc decl cables cubeUnits
    F H w publicWords powerSlots exterior rectangle reader : ℕ) :
    let c := phaseCharges core geometry fixed R V entries cells bundles desc decl cables cubeUnits F H w
      publicWords powerSlots exterior rectangle reader
    c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤
      completeAllowance core geometry fixed R V entries cells bundles desc decl cables cubeUnits (2*F) H w
        publicWords powerSlots exterior (rectangle+reader) := by
  dsimp [phaseCharges,completeAllowance,beforeDirectory,argumentDirectory,directoryWork,cellWork]
  exact le_of_eq (by ring)

/-- Once the group traversal has produced its real vertex count, the separate
ID and suffix budget fits the fixed-format local window regardless of the
number of public cable rows. -/
theorem packetID_window (n b h K s width vertices units : ℕ) (nonempty : 1 ≤ units)
    (visited : vertices ≤ BorderVNP.Cube.TeamRowClock.physicalCoefficient n b h K s * units) :
    packetIDTicks vertices width ≤ cubeCoefficient n b h K s width*units := by
  rw [packetIDTicks_eq]
  unfold cubeCoefficient
  have cost := Nat.mul_le_mul_left (43+33*width) visited
  have one := Nat.mul_le_mul_left 109 nonempty
  rw [mul_one] at one
  calc
    _ ≤ 109*units+(43+33*width)*(BorderVNP.Cube.TeamRowClock.physicalCoefficient n b h K s*units) :=
      Nat.add_le_add one cost
    _ ≤ _ := by ring_nf; omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end
