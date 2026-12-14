-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0336
import OAI.Fused.B0310
import OAI.Fused.B0322x2
import OAI.Fused.B0266x0
import OAI.Fused.B0323x1
import OAI.Fused.B0208
import OAI.Fused.B0353x0
import OAI.Fused.B0280x0
import OAI.Fused.B0337
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost

-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedStrictScatter
section
/-! # All three scatters at one incident side of a strict group row

The copied common words supply every routed bit in public packet order
followed by both ordered singleton families. The two oriented passes
restore the symbol registers before the vertex-directory pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- Layout of one complete physical row under the installed frame and power table. -/
def layout (power header : ℕ) : OwnedRowSetup.Layout :=
  ⟨d,blocks,h*b,power,header,D.base⟩

/-- Packet scatter followed by both ordered singleton passes. -/
def strictScatter (n b h K s : ℕ) : Code := .seq (packetStage n b h K s) (doubleStage n)

/-- Data and allocation bounds for the singleton reservation and the real source words. -/
structure SingleRoom (w n d len frame bank : ℕ) : Prop where
  /-- Highest primary singleton frame operand. -/
  frameFit : frame+88 < 2^w
  /-- All product label-pair keys fit. -/
  keys : d^(n+1)*d^(n+1) ≤ 2^w
  /-- The whole singleton output interval, including its sentinel. -/
  allocation : bank+d^(n+1)*d^(n+1)*len < 2^w

/-- The full native scatter starting from the routed strict-row lists. Every
call consumes the correct private choices and the end of the crossing stream
is the actual end of the common list. -/
theorem strictScatter_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (power header bank : ℕ)
    (value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool)
    (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (sel : r 36 = word w D.selector) (cross : r 37 = word w D.crossing)
    (stride : D.stride = bankWidth n b h K s)
    (loaded : (layout D power header).Loaded n (readings pub) (readings m))
    (fit : PacketRoom (layout D power header) w n b h K s (pub 0).val)
    (singleFit : SingleRoom w n d (blocks*(h*b)) (pub 0).val bank)
    (protect : Protected (layout D power header) n (pub 0).val src)
    (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = d^(n+1)) (bankAt : readings m ((pub 0).val+88) = bank)
    (sels : Resident src m D.selector (commonSelectors D.select D.axis D.pair))
    (crosses : Resident src m D.crossing (commonCrossings b D.axis D.pair D.select D.supply (fun z => value z.1.val z.2)))
    (packetDest : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ j < bankWidth n b h K s,
      OwnedVertex.bankAt D.base D.stride p+j ∉ src ∧ OwnedVertex.bankAt D.base D.stride p+j < 2^w)
    (singleDest : ∀ u v : Label (n+1) d, ∀ j < blocks*(h*b),
      let addr := singleBase bank (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j
      addr ∉ src ∧ addr < 2^w) :
    let N := singlePairTrials n d
    let endP := D.before m (packetTrials n d blocks)
    let first := D.singletonRow D.pair.val.1 D.pair.val.2 bank endP.sel endP.cross value
    let endA := first.before endP.mem N
    let second := D.singletonRow D.pair.val.2 D.pair.val.1 bank endP.sel endA.1 value
    let endB := second.before endA.2 N
    TraceRun pub mac (strictScatter n b h K s) r m
      (rowChoices packetTrialValid D.choices ++ (rowChoices first.selected first.localBits ++
        rowChoices second.selected second.localBits))
      (packetStageCost n d blocks b h K s+(singleStageCost first+(3+(singleStageCost second+3)))) (fun t mt =>
        Keeps r t ∧ t 36 = word w endP.sel ∧ t 37 = word w endB.1 ∧ mt = endB.2 ∧
        endB.1 = D.crossing+(commonCrossings b D.axis D.pair D.select D.supply (fun z => value z.1.val z.2)).length ∧
        ∀ j ∈ src, mt j = m j) := by
  intro N endP first endA second endB
  obtain ⟨pReady,aReady,bReady,fullEnd,unchanged⟩ := D.strictRows_prepared src m bank value sels crosses packetDest singleDest
  have prefixRun := packetStage_run (layout D power header) D pub mac src r m entry group sel cross loaded fit
    rfl stride pReady
  let post (t : Bank w) (mt : Memory w) := Keeps r t ∧ t 36 = word w endP.sel ∧ t 37 = word w endB.1 ∧
    mt = endB.2 ∧ endB.1 = D.crossing+(commonCrossings b D.axis D.pair D.select D.supply (fun z => value z.1.val z.2)).length ∧
    ∀ j ∈ src, mt j = m j
  apply prefixRun.seq (Q := post)
  rintro u mu ⟨keep,h36,h37,hm⟩
  subst mu
  have source j hj := D.before_source m pReady (packetTrials n d blocks) j hj
  have load := protect.loaded loaded source
  have secondRun := doubleStage_run pub mac (layout D power header) first second src u endP.mem
    (entry.keep keep) rfl rfl rfl rfl rfl rfl h36 h37 load fit.layout protect aReady bReady frameZ frameBank
    ((congrArg Fin.val (source _ frameZ)).trans zAt) ((congrArg Fin.val (source _ frameBank)).trans bankAt)
    singleFit.frameFit singleFit.keys singleFit.allocation
  apply secondRun.mono le_rfl
  rintro t mt ⟨rest,rs,rc,mem⟩
  exact ⟨fun j hj => (rest j hj).trans (keep j hj),rs,rc,mem,fullEnd,fun j hj =>
    (congrFun mem j).trans (unchanged j hj)⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedProgram
section
/-! # Concrete programs for each incident side of a team-owned row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

/-- One incident side of a strict symbol pair. Scatter the native packets and
both singleton orientations, then append the owned vertices to the directory. -/
def strictSide (n b h K s : ℕ) : Code :=
  .seq (strictScatter n b h K s) (.seq (OwnedRowSetup.packet n b h K s) (OwnedVertex.vertexRow n))

/-- An equal-symbol row has one ordered singleton pass. -/
def diagonalSide (n : ℕ) : Code := singleStage n

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRawSingleFrame
section
/-! # Protected words through a singleton row on arbitrary routed input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Physical.Owned Cube.Scatter VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM Owned CellDispatch

/-- In a returning singleton row, only accepted families can write and each writes in its
real ordered-pair interval. All protected source words and low loop controls survive, even
if a crossing word read by the scatter is an arbitrary machine word. -/
theorem singleLoop_raw_frame {w n d len : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (D : SingleRowData n d len) (src : Set ℕ) (orig : Bank w) (old : Memory w)
    (ready : singleReady D.axis D.left D.right 0 (.ofWords orig old)) (width : readings orig 21 = len)
    (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings old ((pub 0).val+56) = d^(n+1)) (bankAt : readings old ((pub 0).val+88) = D.bank)
    (room : SingleRoom w n d len (pub 0).val D.bank)
    (protect : ∀ k : Fin (singlePairTrials n d), D.selected k → ∀ x ∈ src, x < D.address k ∨ D.address k+len ≤ x)
    {es t mt} (path : Runs pub mac (rowLoop (singleCandidate n) scatterSingle) orig old es t mt) :
    (∀ j : Reg, j.val < 24 → j ≠ 18 → t j = orig j) ∧ (∀ x ∈ src, mt x = old x) ∧ t 36 = orig 36 := by
  let I (r : Bank w) (m : Memory w) := (∀ j : Reg, j.val < 24 → j ≠ 18 → r j = orig j) ∧
    ∀ x ∈ src, m x = old x
  let body := Code.seq (singleCandidate n) (.seq (.ifEq 40 1 scatterSingle .nop) (.binary .add 18 18 1))
  have step {r : Bank w} {m : Memory w} {gs u mu} (inv : I r m) (lt : r 18 < r 19)
      (run : Runs pub mac body r m gs u mu) : I u mu := by
    obtain ⟨r0,r1,r10,r11,r12,r14,r15,_,r19⟩ := ready
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (inv.1 j hj hn)
    let k : Fin (singlePairTrials n d) := ⟨readings r 18, by
      have h19 : readings r 19 = singlePairTrials n d := (low _ (by decide) (by decide)).trans r19
      exact h19 ▸ lt⟩
    obtain ⟨_,v,mv,_,_,candidate,tail⟩ := seq_split run
    obtain ⟨_,y,my,_,_,branch,inc⟩ := seq_split tail
    obtain ⟨fu,fv,key,dst⟩ := D.fits k room.keys room.allocation
    have prepared := (singleCandidate_run pub mac r m D.axis D.left D.right k
      ((low 0 (by decide) (by decide)).trans r0) ((low 1 (by decide) (by decide)).trans r1)
      ((low 10 (by decide) (by decide)).trans r10) ((low 11 (by decide) (by decide)).trans r11)
      ((low 12 (by decide) (by decide)).trans r12) ((low 14 (by decide) (by decide)).trans r14)
      ((low 15 (by decide) (by decide)).trans r15) rfl fu fv).asTest (singleCandidate_deterministic n)
    obtain ⟨lcode,rcode,flag,preserve,sameMem⟩ := (prepared.sound candidate).2
    have v1 : readings v 1 = 1 := (preserve _ (by decide)).trans ((low _ (by decide) (by decide)).trans r1)
    have v21 : readings v 21 = len := (preserve _ (by decide)).trans ((low _ (by decide) (by decide)).trans width)
    have mb (x : ℕ) (hx : x ∈ src) : mv x = old x :=
      (Fin.ext (congrFun sameMem x)).trans (inv.2 x hx)
    have lowY (j : Reg) (hj : j.val < 24) : y j = v j :=
      branch.keepsReg ((by decide : ∀ j : Reg, j.val < 24 → (Code.ifEq 40 1 scatterSingle .nop).keeps j = true) j hj)
    have lowU (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) : u j = orig j :=
      (inc.keepsReg (by simp [Code.keeps,hn])).trans ((lowY j hj).trans ((Fin.ext (preserve j hj)).trans (inv.1 j hj hn)))
    have im : mu = my := by
      have bump : Runs pub mac (.binary .add 18 18 1) y my [tick w] (Function.update y 18 (y 18+y 1)) my :=
        Runs.localStep _ rfl rfl
      exact (inc.unique_of_deterministic (by decide) bump).2.2
    obtain ⟨_,_,chosen⟩ := eq_split branch
    refine ⟨lowU,fun x hx => im ▸ ?_⟩
    by_cases passed : v 40 = v 1
    · rw [ite_eq_left passed] at chosen
      have ok : D.selected k := by
        by_contra wrong
        have wrong' : ¬ singleTrialValid D.axis D.left D.right k := wrong
        have h40 : readings v 40 = 0 := by simpa only [NatState.ofWords,ite_eq_right wrong'] using flag
        have eqn : readings v 40 = readings v 1 := congrArg Fin.val passed
        omega
      have oldZ := (congrArg Fin.val (mb _ frameZ)).trans zAt
      have oldB := (congrArg Fin.val (mb _ frameBank)).trans bankAt
      exact (scatterSingle_raw_outside D.bank (d^(n+1)) len (D.codes k).1 (D.codes k).2
        lcode rcode v21 oldZ oldB room.frameFit key dst chosen x (protect k ok x hx)).trans (mb x hx)
    · rw [ite_eq_right passed] at chosen
      have nop : Runs pub mac .nop v mv [tick w] v mv := Runs.localStep _ rfl rfl
      exact (congrFun (chosen.unique_of_deterministic (by decide) nop).2.2 x).trans (mb x hx)
  have result := (path.while_invariant 18 19 body I step rfl ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩).1
  have k36 := (singleCandidate_frame n).2.1
  have kept : (rowLoop (singleCandidate n) scatterSingle).keeps 36 = true := by
    change ((singleCandidate n).keeps 36 && true) = true
    simpa only [Bool.and_true] using k36
  exact ⟨result.1,result.2,path.keepsReg kept⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedStrictSide
section
/-! # Full execution of an incident strict symbol row

The RAM reads the same delivered selector and crossing lists for either
incident group. It guesses that group's physical private bits, stores the
two ordered singleton families, and writes the exact three-word directory
records obtained by reading the packet bank that this execution produced.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned

variable {w n d blocks b h K s : ℕ}

/-- Physical addresses and singleton bits for an incident strict row. -/
structure SideData (n d blocks b h : ℕ) where
  /-- Address of the consecutive public powers of the alphabet size. -/
  power : ℕ
  /-- Address of the installed secondary header. -/
  header : ℕ
  /-- Start of the separate ordered singleton banks. -/
  bank : ℕ
  /-- Current append position in the vertex directory. -/
  out : ℕ
  /-- Actual routed singleton values for both orientations. -/
  value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool

variable (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)

/-- The three physical memory updates before writing the directory. -/
def scattered (m : Memory w) : Memory w :=
  let p := D.before m (packetTrials n d blocks)
  let a := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank p.sel p.cross A.value
  let e := a.before p.mem (singlePairTrials n d)
  let c := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank p.sel e.1 A.value
  (c.before e.2 (singlePairTrials n d)).2

/-- Number of native instructions needed for the packet and ordered singleton
scatters, both orientation swaps, and the directory traversal. -/
def sideCost : ℕ :=
  let a := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank 0 0 A.value
  let c := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank 0 0 A.value
  packetStageCost n d blocks b h K s + (singleStageCost a+(3+(singleStageCost c+3))) +
    vertexStageCost n d blocks b h K s

/-- All real words, operands and disjoint addressed ranges needed by the native program. -/
structure SideReady (pub : Arg → Word w) (src : Set ℕ) (r : Bank w) (m : Memory w) : Prop where
  entry : Entry D.axis D.pair.val.1 D.pair.val.2 r
  group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val
  sel : r 36 = word w D.selector
  cross : r 37 = word w D.crossing
  output : readings r 7 = A.out
  stride : D.stride = bankWidth n b h K s
  loaded : (layout D A.power A.header).Loaded n (readings pub) (readings m)
  fit : PacketRoom (layout D A.power A.header) w n b h K s (pub 0).val
  singleFit : SingleRoom w n d (blocks*(h*b)) (pub 0).val A.bank
  protect : Protected (layout D A.power A.header) n (pub 0).val src
  frameZ : (pub 0).val+56 ∈ src
  frameBank : (pub 0).val+88 ∈ src
  zAt : readings m ((pub 0).val+56) = d^(n+1)
  bankAt : readings m ((pub 0).val+88) = A.bank
  sels : Resident src m D.selector (commonSelectors D.select D.axis D.pair)
  crosses : Resident src m D.crossing (commonCrossings b D.axis D.pair D.select D.supply (fun z => A.value z.1.val z.2))
  packetDest : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ j < bankWidth n b h K s,
    OwnedVertex.bankAt D.base D.stride p+j ∉ src ∧ OwnedVertex.bankAt D.base D.stride p+j < 2^w
  singleDest : ∀ u v : Label (n+1) d, ∀ j < blocks*(h*b),
    let addr := singleBase A.bank (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j
    addr ∉ src ∧ addr < 2^w
  packetsBeforeSingletons : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.bank
  singletonsBeforeDirectory : A.bank+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ A.out
  directoryRoom : A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) < 2^w

/-- Exact outer control registers, two stream cursors, dense directory append
position and the full memory, including all previous directory words. -/
structure SideResult (src : Set ℕ) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) : Prop where
  keep : ∀ j, Control j → j ≠ 7 → t j = r j
  selector : t 36 = word w (D.selector+(commonSelectors D.select D.axis D.pair).length)
  crossing : t 37 = word w (D.crossing+(commonCrossings b D.axis D.pair D.select D.supply (fun z => A.value z.1.val z.2)).length)
  output : readings t 7 = A.out+(2*blocks*(d.choose 2)^n)*(3*2^n)
  image : readings mt = (OwnedVertex.rowImage (blocks := blocks) D.axis D.pair D.high D.base D.stride
    (selectorWidth n K h) A.out (readings (scattered D A m)) (packetTrials n d blocks)).2
  source : ∀ j ∈ src, j < A.out → mt j = m j
  above : ∀ j ∈ src, A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ j → mt j = m j

/-- All packet selector words survive both later singleton passes. -/
theorem scattered_stored (m : Memory w) (positive : 1 < 2^w) (stride : bankWidth n b h K s ≤ D.stride)
    (separate : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.bank) (p : Packet n d blocks) (hp : p.1.1 D.axis = D.pair) :
    SelectorRead.Stored (readings (scattered D A m)) (OwnedVertex.bankAt D.base D.stride p) (D.select p) := by
  let t := (packetRowEquiv D.axis D.pair).symm ⟨p,hp⟩
  have he : (packetRowEquiv D.axis D.pair t).val = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
  have idx := trialPacketIndex_lt D.axis D.pair t.val
  rw [trialPacketIndex_eq D.axis D.pair t,he] at idx
  have step := Nat.mul_le_mul_right D.stride idx
  change (packetIndex p+1)*D.stride ≤ _ at step
  rw [Nat.add_mul,one_mul] at step
  have width : selectorWidth n K h ≤ D.stride := by unfold bankWidth supplyBase at stride; omega
  intro j
  have below : OwnedVertex.bankAt D.base D.stride p+j.val < A.bank := by
    unfold OwnedVertex.bankAt
    have bound := j.isLt
    omega
  unfold scattered readings
  rw [SingleRowData.before_below_bank _ _ _ _ below,SingleRowData.before_below_bank _ _ _ _ below]
  exact D.final_stored m positive stride p hp j

/-- On each incident side, the native row realizes the prescribed physical
private choices and appends the records for exactly its owned half-cubes. -/
theorem strictSide_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (ready : SideReady D A pub src r m) :
    TraceRun pub mac (strictSide n b h K s) r m (rowChoices packetTrialValid D.choices) (sideCost D A)
      (SideResult D A src r m) := by
  let np := packetTrials n d blocks
  let ns := singlePairTrials n d
  let ep := D.before m np
  let a := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank ep.sel ep.cross A.value
  let ea := a.before ep.mem ns
  let c := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank ep.sel ea.1 A.value
  let ec := c.before ea.2 ns
  let l := layout D A.power A.header
  have start := strictScatter_run D pub mac src r m A.power A.header A.bank A.value ready.entry ready.group
    ready.sel ready.cross ready.stride ready.loaded ready.fit ready.singleFit ready.protect ready.frameZ ready.frameBank
    ready.zAt ready.bankAt ready.sels ready.crosses ready.packetDest ready.singleDest
  change TraceRun pub mac (strictScatter n b h K s) r m
    (rowChoices packetTrialValid D.choices ++ (rowChoices a.selected a.localBits ++ rowChoices c.selected c.localBits)) _ _ at start
  rw [strictChoices a D.pair.property.ne,strictChoices c D.pair.property.ne',List.append_nil,List.append_nil] at start
  have run := start.seq (Q := SideResult D A src r m) (fun u mu ⟨keep,hs,hc,hm,ending,unchanged⟩ => by
    have hu : mu = scattered D A m := hm
    have positive : 1 < 2^w := by have := ready.fit.layout.primary; omega
    have stored := scattered_stored D A m positive ready.stride.ge ready.packetsBeforeSingletons
    have bound : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.out :=
      ready.packetsBeforeSingletons.trans ((Nat.le_add_right ..).trans ready.singletonsBeforeDirectory)
    apply (vertexStage_run l D pub mac u mu A.out (ready.entry.keep keep) ((congrArg Fin.val (keep 3 (by decide))).trans ready.group)
      (ready.protect.loaded ready.loaded unchanged) ready.fit rfl ready.stride ((congrArg Fin.val (keep 7 (by decide))).trans ready.output)
      bound ready.directoryRoom (hu ▸ stored)).mono le_rfl
    rintro t mt ⟨rest,h36,h37,output,image⟩
    have low := (OwnedVertex.rowImage_frame (blocks := blocks) D.axis D.pair D.high D.base D.stride
      (selectorWidth n K h) A.out (readings mu) np).2
    have high := OwnedVertex.rowImage_above (blocks := blocks) D.axis D.pair D.high D.base D.stride
      (selectorWidth n K h) A.out (readings mu) np
    dsimp only at high
    rw [OwnedVertex.rowImage_cursor,OwnedVertex.selectedPrefix_end] at high
    exact ⟨fun j hj h7 => (rest j hj h7).trans (keep j hj),
      h36.trans (hs.trans (congrArg (word w) (D.final_cursors m).1)),
      h37.trans (hc.trans (congrArg (word w) ending)),output,hu ▸ image,
      fun j hj hlow => Fin.ext (((congrFun image j).trans (low j hlow)).trans (congrArg Fin.val (unchanged j hj))),
      fun j hj hhigh => Fin.ext (((congrFun image j).trans (high j hhigh)).trans (congrArg Fin.val (unchanged j hj)))⟩)
  have ticks : packetStageCost n d blocks b h K s +
      (singleStageCost a+(3+(singleStageCost c+3))) + vertexStageCost n l.d l.blocks b h K s = sideCost D A := rfl
  change TraceRun pub mac (strictSide n b h K s) r m (_ ++ []) (packetStageCost n d blocks b h K s +
    (singleStageCost a+(3+(singleStageCost c+3))) + vertexStageCost n l.d l.blocks b h K s) _ at run
  rwa [List.append_nil,ticks] at run

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingBanksSide
section
/-! # Actual strict-side return words below the vertex-directory append cursor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages
open VPVNP.BurstRAM Tally
open private singleAddr_range from OAI.Fused.B0353x0

variable {n d blocks b h K s w : ℕ} (A : Data n d blocks b h K s)

/-- Primary and secondary addresses supplied to the actual strict-side return. -/
def Data.side (power header out : ℕ) : SideData n d blocks b h :=
  ⟨power,header,A.singleBase,out,A.value⟩

private theorem packet_end_le (p : Packet n d blocks) : A.packetAddr p + bankWidth n b h K s ≤
    A.packetBase+(d*d)^(n+1)*2*blocks*bankWidth n b h K s := by
  let pair := p.1.1 A.axis
  let t := (packetRowEquiv A.axis pair).symm ⟨p,rfl⟩
  have he : (packetRowEquiv A.axis pair t).val = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
  have idx := trialPacketIndex_lt A.axis pair t.val
  rw [trialPacketIndex_eq A.axis pair t,he] at idx
  have cap := Nat.mul_le_mul_right (bankWidth n b h K s) idx
  rw [Nat.succ_mul] at cap
  change A.packetBase+packetIndex p*bankWidth n b h K s+bankWidth n b h K s ≤ _
  omega

/-- A disjoint whole-bank allocation gives the separation used by all folded row proofs. -/
theorem Data.separate_of_allocated (cap : A.packetBase+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ A.singleBase) :
    A.Separate := fun p => Or.inl ((packet_end_le A p).trans cap)

/-- All physical input words lie below the genuine append cursor. -/
theorem Data.bankWord_lt {out : ℕ}
    (pack : A.packetBase+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ A.singleBase)
    (singles : A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ out) (a : ℕ) (word : A.BankWord a) : a < out := by
  rcases word with ⟨q,rfl⟩ | ⟨p,j,rfl⟩
  · exact (singleAddr_range A q).2.trans_le singles
  · exact (Nat.add_lt_add_left j.isLt _).trans_le ((packet_end_le A p).trans
      (pack.trans ((Nat.le_add_right _ _).trans singles)))

/-- The memory of an actual native strict-side return agrees on every reserved bank
word with its genuine packet and two consecutive singleton scatter updates. -/
theorem Data.strictSide_words {pub : Arg → Word w} {src : Set ℕ} {r t : Bank w} {m mt : Memory w}
    (pair : Symbols d) (high : Bool) (sel cross power header out : ℕ)
    (ready : SideReady (A.packet pair high sel cross) (A.side power header out) pub src r m)
    (result : SideResult (A.packet pair high sel cross) (A.side power header out) src r m t mt) :
    ∀ a, A.BankWord a → mt a = A.strictMem pair high sel cross m a := by
  intro a ha
  have below := A.bankWord_lt ready.packetsBeforeSingletons ready.singletonsBeforeDirectory a ha
  have keep := (OwnedVertex.rowImage_frame (blocks := blocks) A.axis pair high A.packetBase
    (bankWidth n b h K s) (selectorWidth n K h) out (readings (A.strictMem pair high sel cross m))
    (packetTrials n d blocks)).2 a below
  exact Fin.ext ((congrFun result.image a).trans keep)

/-- The real positive strict-row trace gives the reserved words, including when a
single team will execute the opposing side later in the ordered scan. -/
theorem Data.strictSide_run_words (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (pair : Symbols d) (high : Bool) (sel cross power header out : ℕ)
    (ready : SideReady (A.packet pair high sel cross) (A.side power header out) pub src r m) :
    let D := A.packet pair high sel cross
    let S := A.side power header out
    Owned.TraceRun pub mac (strictSide n b h K s) r m (Owned.rowChoices packetTrialValid D.choices) (sideCost D S)
      (fun t mt => SideResult D S src r m t mt ∧ ∀ a, A.BankWord a → mt a = A.strictMem pair high sel cross m a) := by
  intro D S
  apply (strictSide_run D S pub mac src r m ready).mono le_rfl
  intro t mt result
  exact ⟨result,A.strictSide_words pair high sel cross power header out ready result⟩

/-- The diagonal program's returned memory is exactly the one-family scatter image,
with the original selector cursor and the true updated crossing cursor. -/
theorem Data.diagonalSide_run_words (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (src : Set ℕ) (r : Bank w) (m : Memory w) (g : Fin d) (sel cross power header : ℕ)
    (entry : Entry A.axis g g r) (rs : r 36 = DiagonalResidueRAM.word w sel)
    (rc : r 37 = DiagonalResidueRAM.word w cross)
    (loaded : (⟨d,blocks,h*b,power,header,A.packetBase⟩ : OwnedRowSetup.Layout).Loaded n (readings pub) (readings m))
    (fit : (⟨d,blocks,h*b,power,header,A.packetBase⟩ : OwnedRowSetup.Layout).Fits w n (readings pub 0))
    (prepared : (A.single g g sel cross).PreparedRow src m)
    (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = d^(n+1)) (base : readings m ((pub 0).val+88) = A.singleBase)
    (room : SingleRoom w n d (blocks*(h*b)) (pub 0).val A.singleBase) :
    let D := A.single g g sel cross
    Owned.TraceRun pub mac (diagonalSide n) r m (Owned.rowChoices D.selected D.localBits) (singleStageCost D)
      (fun t mt => Keeps r t ∧ t 36 = DiagonalResidueRAM.word w sel ∧
        t 37 = DiagonalResidueRAM.word w (D.before m (singlePairTrials n d)).1 ∧ mt = A.rowMem g g sel cross m) := by
  intro D
  let layout : OwnedRowSetup.Layout := ⟨d,blocks,h*b,power,header,A.packetBase⟩
  have run := singleStage_run pub mac layout D src r m entry rs rc loaded fit prepared frameZ frameBank
    zAt base room.frameFit room.keys room.allocation
  simpa only [Data.rowMem,dite_eq_right (lt_irrefl g),diagonalSide,singleStageCost,layout,D,Data.single] using run

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedGroups
section
/-! # The concrete owned-group program in the signed evaluator

The row-role scan scatters the incident packet and singleton streams, writes
one triple per owned vertex, recomputes the declared row and checks it. The
directory's frame-46 count is obtained from its final word cursor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA

/-- A strict role scatters its half cube and both singleton orientations, appends
its owned vertex triples, then checks the freshly recomputed declaration row. -/
def strictRole (n b h K s : ℕ) : Code :=
  (OwnedStages.strictSide n b h K s).seq (LocalRow.strictChecked n b h K s)

/-- A repeated-symbol role handles its one singleton orientation and checks
its declared directional lengths. -/
def diagonalRole (n b h K s : ℕ) : Code :=
  (OwnedStages.diagonalSide n).seq (LocalRow.diagonalChecked n b h K s)

/-- Start appending three-word vertex records at the directory pointer in field 78. -/
def startVertices : Code := readFrame 7 62 63 78

/-- Convert the advanced word cursor into a vertex count and publish it in frame 46. -/
def finishVertices : Code := .block [readFrame 54 62 63 78,.binary .sub 55 7 54,
  .constant 56 3,.binary .div 55 55 56,writeFrame 55 62 63 46]

/-- Complete finite native group-stage bytecode used before emitting packet-call identifiers. -/
def ownedGroups (n b h K s : ℕ) : Code := .block [startVertices,
  scan (strictRole n b h K s) (diagonalRole n b h K s),finishVertices]

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedSelectorRows
section
/-! # Actual selector and declared words read after an owned scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.OwnedStages Physical Physical.Owned Tally Scatter VPVNP.BurstRAM

variable {w n d blocks b h K s : ℕ} {D : PacketRowData n d blocks b h K s} {A : SideData n d blocks b h}
variable {pub : Arg → Word w} {src : Set ℕ} {r t : Bank w} {m mt : Memory w}

/-- The selector bank seen by the per-role declaration verifier is the selector
tuple that the actual packet scatter consumed. All later singleton and vertex
writes have been accounted for. -/
theorem stored_after_strictSide (ready : SideReady D A pub src r m) (result : SideResult D A src r m t mt)
    (p : Packet n d blocks) (hp : p.1.1 D.axis = D.pair) :
    SelectorRead.Stored (readings mt) (OwnedVertex.bankAt D.base D.stride p) (D.select p) := by
  have positive : 1 < 2^w := by have := ready.singleFit.frameFit; omega
  have hs := scattered_stored D A m positive ready.stride.ge ready.packetsBeforeSingletons p hp
  have before : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.out := ready.packetsBeforeSingletons.trans
    ((Nat.le_add_right _ _).trans ready.singletonsBeforeDirectory)
  intro j
  let params := layout D A.power A.header
  have near := (LocalRow.packetWord_between (l := params) (b := b) (s := s) p j).2
  rw [LocalRow.head_eq] at near
  change D.base+packetIndex p*bankWidth n b h K s+j.val <
    D.base+(d*d)^(n+1)*2*blocks*bankWidth n b h K s at near
  rw [← ready.stride] at near
  have ha : OwnedVertex.bankAt D.base D.stride p+j.val < A.out := near.trans_le before
  have retained := (OwnedVertex.rowImage_frame (blocks := blocks) D.axis D.pair D.high D.base
    D.stride (selectorWidth n K h) A.out (readings (scattered D A m)) (packetTrials n d blocks)).2 _ ha
  exact ((congrFun result.image _).trans retained).trans (hs j)

/-- The actual header and every entry of the decoded declaration table are
resident in the physical input words retained by row scatters. -/
structure CheckImage {w : ℕ} (l : OwnedRowSetup.Layout) (src : Set ℕ) (n actual claimed : ℕ)
    (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ) (m : Memory w) : Prop where
  actualAt : readings m l.header = actual
  claimedAt : readings m (l.header+1) = claimed
  table : CubeLengths.StoredRows (readings m) claimed rows
  headerWords : l.header ∈ src ∧ l.header+1 ∈ src
  rowWords : ∀ (u v : Fin l.d) (j : Fin (n+1)),
    claimed + (CubeLengths.entryOrder l.d (n+1) ((u,v),j)).val ∈ src

/-- The authentic header and physical declared row survive every stage that
keeps the designated source addresses. -/
theorem CheckImage.transfer {w n actual claimed : ℕ} {l : OwnedRowSetup.Layout} {src : Set ℕ}
    {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {m mt : Memory w}
    (im : CheckImage l src n actual claimed rows m) (keep : ∀ a ∈ src, mt a = m a) :
    CheckImage l src n actual claimed rows mt := by
  refine ⟨(congrArg Fin.val (keep _ im.headerWords.1)).trans im.actualAt,
    (congrArg Fin.val (keep _ im.headerWords.2)).trans im.claimedAt,?_,im.headerWords,im.rowWords⟩
  intro u v j
  exact (congrArg Fin.val (keep _ (im.rowWords u v j))).trans (im.table u v j)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamDeclarationChecks
section
/-! # Declaration entries forced by actual returning owned-role visits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.LocalRow RoutingISA.CellDispatch Cube.Physical Cube.Physical.Owned Cube.Tally VPVNP.BurstRAM

/-- Addresses of the table, subtotal workspace, and selector bank on the team that checks the row. -/
structure CheckAddresses where
  /-- Base of the powers of the alphabet size. -/
  powers : ℕ
  /-- Secondary header. -/
  header : ℕ
  /-- Physical selector and packet bank. -/
  bank : ℕ
  /-- Temporary row of recomputed subtotals. -/
  actual : ℕ
  /-- Dense table of advertised coordinate counts. -/
  claimed : ℕ

/-- The frame operands read by the strict and diagonal role programs. -/
def CheckAddresses.layout (v : CheckAddresses) (d blocks b h : ℕ) : OwnedRowSetup.Layout :=
  ⟨d,blocks,h*b,v.powers,v.header,v.bank⟩

/-- Concrete metadata and word values at the checker entry, after the scatter. The table
contains the received declaration. The subtotal area may initially contain arbitrary words. -/
structure CheckWords {n d w : ℕ} (blocks b h K s : ℕ) (v : CheckAddresses) (pub : Arg → Word w)
    (decl : LengthDeclaration n d) (x y : Fin d) (r : Bank w) (m : Memory w) : Prop where
  /-- Frame operands and addressable powers. -/
  loaded : (v.layout d blocks b h).Loaded n (readings pub) (readings m)
  /-- Actual-row pointer. -/
  actual : readings m v.header = v.actual
  /-- Claimed-row pointer. -/
  claimed : readings m (v.header+1) = v.claimed
  /-- All claimed table words came from the declaration. -/
  table : CubeLengths.StoredRows (readings m) v.claimed decl.2
  /-- The concrete scratch and table intervals fit and have the required order. -/
  space : Space (v.layout d blocks b h) w n b h K s (readings pub 0) v.actual v.claimed
  /-- Registers carry the decoded coordinate and the actual two grouping symbols. -/
  entry : OwnedStages.Entry decl.1 x y r

/-- The second program of a genuine strict-side return validates the declared counts of its
row against the actual selector fields surviving the scatter. -/
theorem strictRole_counts {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (decl : LengthDeclaration n d) (select : Packet n d blocks → Selector n K h) (pair : Symbols d)
    {r m es t mt} (run : Runs pub mac (strictRole n b h K s) r m es t mt)
    (inputs : ∀ {gs u mu}, Runs pub mac (OwnedStages.strictSide n b h K s) r m gs u mu →
      ∃ v : CheckAddresses, CheckWords blocks b h K s v pub decl pair.val.1 pair.val.2 u mu ∧
        ∀ p : {p : Packet n d blocks // p.1.1 decl.1 = pair}, SelectorRead.Stored (readings mu)
          (v.bank+packetIndex p.val*bankWidth n b h K s) (select p.val))
    (labels : d^(n+1) ≤ 2^w) (packets : packetTrials n d blocks*(h*s) < 2^w)
    (cap : declarationCap n d blocks b h s < 2^w) :
    ∀ j, decl.2 (Sym2.mk pair.val.1 pair.val.2) j = subtotals itemRow (crossCount b s select) decl.1
      (Sym2.mk pair.val.1 pair.val.2) j := by
  obtain ⟨_,u,mu,_,_,scatter,checked⟩ := seq_split run
  obtain ⟨v,z,stored⟩ := inputs scatter
  have ok := ((strictChecked_run pub mac u mu (v.layout d blocks b h) decl.1 pair b h K s
    v.actual v.claimed select decl.2 z.loaded z.actual z.claimed z.table z.space rfl labels packets cap
    stored z.entry.zero z.entry.one z.entry.axis z.entry.left z.entry.right).sound checked).1
  exact fun j => (ok j).symm

/-- The repeated-symbol role validates its one complete singleton orientation. -/
theorem diagonalRole_counts {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (decl : LengthDeclaration n d) (select : Packet n d blocks → Selector n K h) (x : Fin d)
    {r m es t mt} (run : Runs pub mac (diagonalRole n b h K s) r m es t mt)
    (inputs : ∀ {gs u mu}, Runs pub mac (OwnedStages.diagonalSide n) r m gs u mu →
      ∃ v : CheckAddresses, CheckWords blocks b h K s v pub decl x x u mu)
    (labels : d^(n+1) ≤ 2^w) (cap : declarationCap n d blocks b h s < 2^w) :
    ∀ j, decl.2 (Sym2.mk x x) j = subtotals itemRow (crossCount b s select) decl.1 (Sym2.mk x x) j := by
  obtain ⟨_,u,mu,_,_,scatter,checked⟩ := seq_split run
  obtain ⟨v,z⟩ := inputs scatter
  have ok := ((diagonalChecked_run pub mac u mu (v.layout d blocks b h) decl.1 x b h K s
    v.actual v.claimed select decl.2 z.loaded z.actual z.claimed z.table z.space rfl labels cap
    z.entry.zero z.entry.one z.entry.axis z.entry.left z.entry.right).sound checked).1
  exact fun j => (ok j).symm

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedVertexCount
section
/-! # Publishing the owned vertex count from the actual record cursor

The native directory uses three words for each vertex. The start fragment
reads its base from frame field 78. The finish fragment measures the distance
from that base and publishes its quotient by three in field 46. Both routines
run with a unique unsigned trace of fixed length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

/-- Store the directory count in its public frame word. -/
def publishVertexCount {w : ℕ} (m : Memory w) (frame count : ℕ) : Memory w :=
  Function.update m (frame+46) (Fin.ofNat (2^w) count)

/-- The directory count can be read back at the actual frame address. -/
theorem publishVertexCount_here {w : ℕ} (m : Memory w) (frame count : ℕ) (fit : count < 2^w) :
    readings (publishVertexCount m frame count) (frame+46) = count := by
  simp [publishVertexCount,readings,Fin.ofNat,Nat.mod_eq_of_lt fit]

/-- Every word outside the directory count is preserved. -/
theorem publishVertexCount_other {w : ℕ} (m : Memory w) (frame count x : ℕ) (hx : x ≠ frame+46) :
    publishVertexCount m frame count x = m x := Function.update_of_ne hx ..

/-- The directory startup has four real opcode slots. -/
theorem startVertices_slots : startVertices.slots = 4 := rfl

/-- The two frame accesses and three arithmetic instructions occupy eleven slots. -/
theorem finishVertices_slots : finishVertices.slots = 11 := rfl

variable {w : ℕ}

private def straight : Code → Bool
  | .seq a b => straight a && straight b
  | c => c.isAtom

private theorem straight_length {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub mac c s m es t mt)
    (h : straight c = true) : es.length = c.slots := by
  induction run with
  | @atom c _ _ _ _ _ _ hc _ _ => cases c <;> simp_all [Code.isAtom,Code.slots]
  | seq _ _ ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    rw [List.length_append,Code.slots,ih a,jh b]
  | ifEq | ifLt | choose | whileDone | whileStep => contradiction

private theorem exactReturn {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} {k : ℕ} {P : Bank w → Memory w → Prop}
    (r : TraceRun pub mac c s m [] k P) (run : Runs pub mac c s m es t mt)
    (det : c.deterministic = true) (line : straight c = true) :
    TraceOK es [] c.slots ∧ traceCost es = c.slots ∧ P t mt := by
  obtain ⟨_,_,_,first,good,_,post⟩ := r
  obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic det run
  have size := straight_length first line
  exact ⟨size ▸ good,(first.deterministic_cost det).trans size,post⟩

/-- Start the owned-vertex directory by reading field 78 into the word cursor. -/
theorem startVertices_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame base : ℕ) (hf : readings pub 0 = frame)
    (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base) :
    TraceRun pub mac startVertices s m [] 4 (fun t mt => readings t 7 = base ∧ mt = m) := by
  have safe := readFrame_fixedSafe 7 78 (readings pub) (.ofWords s m) w (by simpa [hf] using fit)
  apply (traceRun_unsigned (startVertices.runFixed pub mac s m safe) (by decide)).mono le_rfl
  intro t mt eqn
  have value := congrArg (fun z : NatState => z.reg 7) eqn
  have memory := congrArg NatState.mem eqn
  simp (config := {decide := true}) [startVertices,readFrame_fixedEval,NatState.ofWords,hf,ptr] at value memory
  exact ⟨value,funext fun j => Fin.ext (congrFun memory j)⟩

/-- Every actual return of the start routine has exactly four ordinary ticks,
no choice bits, and the register and memory described by the directory frame. -/
theorem startVertices_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} {frame base : ℕ} {es t mt}
    (hf : readings pub 0 = frame) (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base)
    (run : Runs pub mac startVertices s m es t mt) :
    TraceOK es [] 4 ∧ traceCost es = 4 ∧ readings t 7 = base ∧ mt = m :=
  exactReturn (startVertices_run pub mac s m frame base hf fit ptr) run (by decide) (by decide)

private theorem finish_raw (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame base : ℕ) (hf : readings pub 0 = frame)
    (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base) (hlo : base ≤ readings s 7) :
    TraceRun pub mac finishVertices s m [] 11 (fun t mt => readings t 7 = readings s 7 ∧
      mt = publishVertexCount m frame ((readings s 7-base)/3)) := by
  let n := (readings s 7-base)/3
  have nf : n < 2^w := (Nat.div_le_self ..).trans_lt ((Nat.sub_le ..).trans_lt (s 7).isLt)
  have val : (Fin.ofNat (2^w) n).val = n := Nat.mod_eq_of_lt nf
  have safeR := fun z => readFrame_fixedSafe 54 78 (readings pub) z w (by simpa [hf] using fit)
  have cap46 : frame+46 < 2^w := by omega
  have c3 : 3 < 2^w := by omega
  have safe : finishVertices.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [finishVertices,Code.block,Code.fixedSafe,Code.fixedEval,
      readFrame_fixedEval,writeFrame,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,
      NatState.ofWords,hf,ptr,safeR,c3,hlo,cap46]
    omega
  apply (traceRun_unsigned (finishVertices.runFixed pub mac s m safe) (by decide)).mono le_rfl
  intro t mt eqn
  have cursor := congrArg (fun z : NatState => z.reg 7) eqn
  have memory := congrArg NatState.mem eqn
  simp (config := {decide := true}) [finishVertices,Code.block,Code.fixedEval,readFrame_fixedEval,
    writeFrame,Code.evalNat,addressOp,NatState.ofWords,hf,ptr] at cursor memory
  refine ⟨cursor,funext fun j => Fin.ext ?_⟩
  have atJ := congrFun memory j
  by_cases same : j = frame+46
  · subst j
    change (mt (frame+46)).val = (publishVertexCount m frame n (frame+46)).val
    rw [publishVertexCount,Function.update_self,val]
    simpa [n,readings] using atJ
  · simpa [readings,publishVertexCount,same] using atJ

/-- An exact number of appended vertex triples is recorded in field 46. -/
theorem finishVertices_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame base count : ℕ) (hf : readings pub 0 = frame)
    (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base)
    (cursor : readings s 7 = base+3*count) :
    TraceRun pub mac finishVertices s m [] 11 (fun t mt =>
      readings t 7 = readings s 7 ∧ mt = publishVertexCount m frame count) := by
  have lo : base ≤ readings s 7 := by omega
  have quotient : (readings s 7-base)/3 = count := by omega
  simpa only [quotient] using finish_raw pub mac s m frame base hf fit ptr lo

/-- On a complete triple boundary the published word reconstructs the final cursor,
including an empty directory. Only the count word changes. -/
theorem finish_count (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame base : ℕ) (hf : readings pub 0 = frame)
    (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base)
    (hlo : base ≤ readings s 7) (aligned : 3 ∣ readings s 7-base) :
    TraceRun pub mac finishVertices s m [] 11 (fun t mt =>
      readings t 7 = base+3*readings mt (frame+46) ∧
      mt = publishVertexCount m frame ((readings s 7-base)/3)) := by
  obtain ⟨n,hn⟩ := aligned
  have cur : readings s 7 = base+3*n := by omega
  have q : (readings s 7-base)/3 = n := by omega
  have nf : n < 2^w := by have := (s 7).isLt; change readings s 7 < 2^w at this; omega
  apply (finishVertices_run pub mac s m frame base n hf fit ptr cur).mono le_rfl
  rintro t mt ⟨h, rfl⟩
  exact ⟨by rw [publishVertexCount_here m frame n nf,h,cur], by rw [q]⟩

/-- Invert any returning finish routine on a directory of exactly `count` triples. -/
theorem finishVertices_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} {frame base count : ℕ} {es t mt}
    (hf : readings pub 0 = frame) (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base)
    (cursor : readings s 7 = base+3*count) (run : Runs pub mac finishVertices s m es t mt) :
    TraceOK es [] 11 ∧ traceCost es = 11 ∧ readings t 7 = readings s 7 ∧
      mt = publishVertexCount m frame count :=
  exactReturn (finishVertices_run pub mac s m frame base count hf fit ptr cursor) run (by decide) (by decide)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end
