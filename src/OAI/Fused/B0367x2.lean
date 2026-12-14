-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0353x2
import OAI.Fused.B0323x1
import OAI.Fused.B0337
import OAI.Fused.B0320x2
import OAI.Fused.B0354
import OAI.Fused.B0336
import OAI.Fused.B0353x0
import OAI.Fused.B0280x0
import OAI.Computability.BorderVNP.CubeTeamOwnedDiagonalRole
import OAI.Fused.B0367x0

-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingBanksPast
section
/-! # Direct chronological bank invariant on the actual returned native memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical HostAddress TeamRows RoutingISA VPVNP.BurstRAM

variable {n blocks b h K s w : ℕ} {l : TeamRowPrepare.Layout} (A : Data n l.d blocks b h K s)

/-- Every owned local view strictly before the native cursor is resident in this memory. -/
def Data.Past (owner : Fin l.d → ℕ) (q : ℕ) (m : Memory w) : Prop :=
  ∀ x : View n l.d blocks (h*b), owner (x.row A.axis).1 = l.teamID →
    (finProdFinEquiv (x.row A.axis)).val < q → A.Holds m x

/-- Empty prefix, for any input memory. -/
theorem Data.past_zero (owner : Fin l.d → ℕ) (m : Memory w) : A.Past (l := l) owner 0 m :=
  fun _ _ h0 => (Nat.not_lt_zero _ h0).elim

/-- The actual returned memory of an owned row extends the invariant. Only the
bank-word readback of the just-executed role is used. Its scratch contents are arbitrary. -/
theorem Data.Past.step {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ}
    {m mt : Memory w} (q : Fin (l.d*l.d)) (old : A.Past (l := l) owner q.val m)
    (sel cross : ℕ) (sep : A.Separate) (hw : 0 < w)
    (words : ∀ a, A.BankWord a → mt a = A.rowMem (pairAt l.d q).1 (pairAt l.d q).2 sel cross m a) :
    A.Past (l := l) owner (q.val+1) mt := by
  intro x owned passed
  apply A.holds_of_words words
  by_cases eq : (finProdFinEquiv (x.row A.axis)).val = q.val
  · have atRow : pairAt l.d q = x.row A.axis := by
      change finProdFinEquiv.symm q = _
      rw [← Fin.ext eq,Equiv.symm_apply_apply]
    rw [atRow]
    exact A.row_hits sep hw sel cross m x
  · exact A.row_keeps sep hw _ _ sel cross m x (old x owned (by omega))

/-- A foreign row cannot be the designated row of any owned view; its actual skip
therefore advances the cursor without a memory change. -/
theorem Data.Past.skip {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {m : Memory w}
    (q : Fin (l.d*l.d)) (old : A.Past (l := l) owner q.val m) (foreign : owner (pairAt l.d q).1 ≠ l.teamID) :
    A.Past (l := l) owner (q.val+1) m := by
  intro x owned passed
  apply old x owned
  by_contra! h
  have eq : finProdFinEquiv (x.row A.axis) = q := Fin.ext (by omega)
  have atRow : pairAt l.d q = x.row A.axis := by change finProdFinEquiv.symm q = _; rw [← eq,Equiv.symm_apply_apply]
  exact foreign (atRow ▸ owned)

/-- At the final cursor, the actual memories carrying this invariant have all physical
endpoint words in the padding verifier's address convention. -/
theorem Data.endBanks_of_past {Team : Type*} (group : Fin l.d → Team) (number : Team → ℕ)
    (pack singles : Team → ℕ) (mem : Team → Memory w) (hw : 0 < w)
    (past : ∀ t, (A.atTeam pack singles t).Past (l := {l with teamID := number t})
      (number ∘ group) (l.d*l.d) (mem t)) :
    EndBanks A.axis group pack singles (fun t => readings (mem t)) (fun q => A.value q.1.val q.2) A.demand K s := by
  apply A.endBanks_of_views hw
  intro t x hit
  exact past t x (congrArg number hit) (finProdFinEquiv (x.row A.axis)).isLt

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRawDoubleStage
section
/-! # Two addressed singleton orientations on unvalidated crossing words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Physical.Owned Cube.Scatter VPVNP.BurstRAM Owned CellDispatch
open private Reversed Reversed.keep swapTrace reverseEntry reverse_twice from OAI.Fused.B0310

variable {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- An actual addressed singleton stage has the row's write confinement, preserves the
outer control bank, and does not move the routed selector cursor. -/
theorem singleStage_raw_frame (l : OwnedRowSetup.Layout) (D : SingleRowData n l.d (l.blocks*l.bc))
    (src : Set ℕ) {r : Bank w} {m : Memory w} {es t mt} (entry : Entry D.axis D.left D.right r)
    (loaded : l.Loaded n (readings pub) (readings m)) (fits : l.Fits w n (readings pub 0))
    (frameZ : (pub 0).val+56 ∈ src) (frameB : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = D.bank)
    (room : SingleRoom w n l.d (l.blocks*l.bc) (pub 0).val D.bank)
    (protect : ∀ k : Fin (singlePairTrials n l.d), D.selected k → ∀ x ∈ src,
      x < D.address k ∨ D.address k+l.blocks*l.bc ≤ x)
    (path : Runs pub mac (singleStage n) r m es t mt) :
    Keeps r t ∧ t 36 = r 36 ∧ ∀ x ∈ src, mt x = m x := by
  obtain ⟨_,u,mu,_,_,setup,loop⟩ := seq_split path
  obtain ⟨ready,_,width,held,im⟩ := ((OwnedRowSetup.single_run pub mac r m l D.axis D.left D.right loaded fits
    entry.zero entry.one entry.axis entry.left entry.right).asTest (by decide) |>.sound setup).2
  have hm : mu = m := funext fun a => Fin.ext (congrFun im a)
  subst mu
  obtain ⟨low,old,sel⟩ := singleLoop_raw_frame D src u m ready width frameZ frameB zAt bankAt room protect loop
  exact ⟨keeps_setup_loop held low,sel.trans (Fin.ext (held _ (by decide))),old⟩

private theorem swap_return {r : Bank w} {m : Memory w} {es t mt} (path : Runs pub mac OwnedRowSetup.swap r m es t mt) :
    Reversed r t ∧ mt = m := by
  obtain ⟨_,_,_,canonical,_,_,post⟩ := swapTrace pub mac r m
  obtain ⟨_,rfl,rfl⟩ := canonical.unique_of_deterministic (by decide) path
  exact post

/-- Both singleton orientations and the two real swaps keep every separated selector or
source cell intact. This statement allows arbitrary values throughout the crossing stream. -/
theorem doubleStage_raw_frame (l : OwnedRowSetup.Layout) (A B : SingleRowData n l.d (l.blocks*l.bc))
    (src : Set ℕ) {r : Bank w} {m : Memory w} {es t mt} (entry : Entry A.axis A.left A.right r)
    (axis : B.axis = A.axis) (left : B.left = A.right) (right : B.right = A.left) (sameBank : B.bank = A.bank)
    (loaded : l.Loaded n (readings pub) (readings m)) (fits : l.Fits w n (readings pub 0))
    (pframe : Protected l n (pub 0).val src) (frameZ : (pub 0).val+56 ∈ src) (frameB : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = A.bank)
    (room : SingleRoom w n l.d (l.blocks*l.bc) (pub 0).val A.bank)
    (protectA : ∀ k : Fin (singlePairTrials n l.d), A.selected k → ∀ x ∈ src,
      x < A.address k ∨ A.address k+l.blocks*l.bc ≤ x)
    (protectB : ∀ k : Fin (singlePairTrials n l.d), B.selected k → ∀ x ∈ src,
      x < B.address k ∨ B.address k+l.blocks*l.bc ≤ x)
    (path : Runs pub mac (doubleStage n) r m es t mt) : Keeps r t ∧ t 36 = r 36 ∧ ∀ x ∈ src, mt x = m x := by
  obtain ⟨_,a,ma,_,_,runA,afterA⟩ := seq_split path
  obtain ⟨_,c,mc,_,_,flipA,afterFlip⟩ := seq_split afterA
  obtain ⟨_,z,mz,_,_,runB,flipB⟩ := seq_split afterFlip
  obtain ⟨keepA,selA,oldA⟩ := singleStage_raw_frame l A src entry loaded fits frameZ frameB zAt bankAt room protectA runA
  obtain ⟨swapA,memA⟩ := swap_return flipA
  subst mc
  have eb : Entry B.axis B.left B.right c := axis ▸ left ▸ right ▸ reverseEntry (entry.keep keepA) swapA
  have zA := (congrArg Fin.val (oldA _ frameZ)).trans zAt
  have bA := (congrArg Fin.val (oldA _ frameB)).trans (bankAt.trans sameBank.symm)
  obtain ⟨keepB,selB,oldB⟩ := singleStage_raw_frame l B src eb (pframe.loaded loaded oldA) fits
    frameZ frameB zA bA (sameBank ▸ room) protectB runB
  obtain ⟨swapB,memB⟩ := swap_return flipB
  have controls := reverse_twice keepA swapA keepB swapB
  obtain ⟨_,_,stableA⟩ := swapA
  obtain ⟨_,_,stableB⟩ := swapB
  exact ⟨controls,
    (stableB 36 (by decide) (by decide) (by decide)).trans
      (selB.trans ((stableA 36 (by decide) (by decide) (by decide)).trans selA)),
    fun x hx => (congrFun memB x).trans ((oldB x hx).trans (oldA x hx))⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRawStrictTail
section
/-! # Selector-bank and source retention to the end of an arbitrary strict-side return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Physical Cube.Physical.Owned Cube.Scatter Cube.Tally VPVNP.BurstRAM Owned OwnedVertex

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)

/-- Geometric and word-size data for the singleton scatters and vertex output. The routed
crossing stream has no value or length precondition here. -/
structure RawTailRoom (pub : Arg → Word w) (src : Set ℕ) : Prop where
  /-- Stable packet stride. -/
  stride : D.stride = bankWidth n b h K s
  /-- Ordinary scalar and packet-loop word room. -/
  fit : PacketRoom (layout D A.power A.header) w n b h K s (pub 0).val
  /-- Word room for each actual singleton family. -/
  single : SingleRoom w n d (blocks*(h*b)) (pub 0).val A.bank
  /-- The physically addressed frame and power words are protected. -/
  frame : Protected (layout D A.power A.header) n (pub 0).val src
  /-- Both singleton lookup fields are protected. -/
  fields : (pub 0).val+56 ∈ src ∧ (pub 0).val+88 ∈ src
  /-- Singleton stores do not alias the protected source words. -/
  dest : ∀ u v : Label (n+1) d, ∀ j < blocks*(h*b),
    singleBase A.bank (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j ∉ src
  /-- Packet slots precede all singleton writes. -/
  beforeSingle : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.bank
  /-- Packet slots precede all vertex writes. -/
  beforeVertices : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.out
  /-- Directory end fits a word. -/
  directory : A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) < 2^w
  /-- Vertex-directory writes miss the designated source words. -/
  separated : ∀ x ∈ src, x < A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ x

/-- Arbitrary actual singleton and vertex returns retain the previously decoded selector
slots. Their input source words may have any values, and the crossing cursor may be anywhere. -/
theorem rawTail_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} (src : Set ℕ)
    {r : Bank w} {m : Memory w} {es u mu fs t mt}
    (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (output : readings r 7 = A.out) (loaded : (layout D A.power A.header).Loaded n (readings pub) (readings m))
    (zAt : readings m ((pub 0).val+56) = d^(n+1)) (bankAt : readings m ((pub 0).val+88) = A.bank)
    (room : RawTailRoom D A pub src)
    (stored : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair →
      SelectorRead.Stored (readings m) (OwnedVertex.bankAt D.base D.stride p) (D.select p))
    (doubleRun : Runs pub mac (doubleStage n) r m es u mu)
    (vertexRun : Runs pub mac (vertexStage n b h K s) u mu fs t mt) :
    (∀ j, Control j → j ≠ 7 → t j = r j) ∧ t 36 = r 36 ∧
      readings t 7 = A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ∧ (∀ x ∈ src, mt x = m x) ∧
      ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair →
        SelectorRead.Stored (readings mt) (OwnedVertex.bankAt D.base D.stride p) (D.select p) := by
  let L := layout D A.power A.header
  let keepSet := src ∪ {x : ℕ | x < A.bank}
  let one := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank 0 0 A.value
  let two := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank 0 0 A.value
  have frame : Protected L n (pub 0).val keepSet := ⟨fun j hj => .inl (room.frame.fields j hj),
    ⟨.inl room.frame.secondary.1,.inl room.frame.secondary.2⟩,fun j hj => .inl (room.frame.powers j hj)⟩
  have sep (X : SingleRowData n d (blocks*(h*b))) (bank : X.bank = A.bank) (k : Fin (singlePairTrials n d))
      (x : ℕ) (hx : x ∈ keepSet) : x < X.address k ∨ X.address k+blocks*(h*b) ≤ x := by
    rcases hx with hs|low
    · by_contra! wrong
      have off : x-X.address k < blocks*(h*b) := by omega
      have ban := room.dest (X.pair k).1 (X.pair k).2 (x-X.address k) off
      rw [← bank] at ban
      change X.address k + (x-X.address k) ∉ src at ban
      rw [show X.address k+(x-X.address k) = x by omega] at ban
      exact ban hs
    · change x < A.bank at low
      exact .inl (low.trans_le (by simp [SingleRowData.address,singleBase,bank]))
  obtain ⟨controls,sel,retained⟩ := doubleStage_raw_frame L one two keepSet entry rfl rfl rfl rfl loaded
    room.fit.layout frame (.inl room.fields.1) (.inl room.fields.2) zAt bankAt room.single
    (fun k _ => sep one rfl k) (fun k _ => sep two rfl k) doubleRun
  have old (x : ℕ) (hx : x ∈ src) := retained x (.inl hx)
  have below (p : Packet n d blocks) (j : Fin (selectorWidth n K h)) :
      OwnedVertex.bankAt D.base D.stride p+j.val < D.base+(d*d)^(n+1)*2*blocks*D.stride := by
    have bound := (LocalRow.packetWord_between (l := L) (b := b) (s := s) p j).2
    rw [LocalRow.head_eq] at bound
    simpa only [L,layout,OwnedVertex.bankAt,room.stride] using bound
  have prefixRetained (p : Packet n d blocks) (row : p.1.1 D.axis = D.pair) :
      SelectorRead.Stored (readings mu) (OwnedVertex.bankAt D.base D.stride p) (D.select p) :=
    fun j => (congrArg Fin.val (retained _ (.inr ((below p j).trans_le room.beforeSingle)))).trans (stored p row j)
  have forward := vertexStage_run L D pub mac u mu A.out (entry.keep controls)
    ((congrArg Fin.val (controls 3 (by decide))).trans group) (room.frame.loaded loaded old) room.fit rfl room.stride
    ((congrArg Fin.val (controls 7 (by decide))).trans output) room.beforeVertices room.directory prefixRetained
  obtain ⟨_,_,_,native,_,_,rest,s36,_,cursor,image⟩ := forward
  obtain ⟨_,rfl,rfl⟩ := native.unique_of_deterministic (vertexStage_deterministic ..) vertexRun
  let N := packetTrials n d blocks
  have low := (rowImage_frame (blocks := blocks) D.axis D.pair D.high D.base D.stride (selectorWidth n K h) A.out (readings mu) N).2
  have high := rowImage_above (blocks := blocks) D.axis D.pair D.high D.base D.stride (selectorWidth n K h) A.out (readings mu) N
  dsimp only at high
  rw [rowImage_cursor,selectedPrefix_end] at high
  refine ⟨fun j hj h7 => (rest j hj h7).trans (controls j hj),s36.trans sel,cursor,?_,?_⟩
  · intro x hx
    have same := (room.separated x hx).elim (low x) (high x)
    exact (Fin.ext ((congrFun image x).trans same)).trans (old x hx)
  · intro p row j
    exact ((congrFun image _).trans (low _ ((below p j).trans_le room.beforeVertices))).trans (prefixRetained p row j)

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedStrictSideInverse
section
/-! # Inverting a full native strict side into its physical bits

Extend the actual finite chronological word to a tape. Its owned packet bits
give a physical realization with the same routed input streams. The resulting
native execution is unique all the way through both ordered singleton passes
and the final directory stores.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned

variable {w n d blocks b h K s : ℕ}

/-- The entire strict-side traversal uses only ordinary register, memory and binary-choice instructions. -/
theorem strictSide_nativeOnly (n b h K s : ℕ) : (strictSide n b h K s).nativeOnly = true := by
  have setup := (OwnedRowSetup.packet n b h K s).nativeOnly_of_unsigned (OwnedRowSetup.packet_unsigned ..)
  have vertices := (OwnedVertex.vertexRow n).nativeOnly_of_unsigned (vertexRow_frame n).1
  have swap : OwnedRowSetup.swap.nativeOnly = true := by decide
  simp only [strictSide,strictScatter,packetStage,doubleStage,Code.nativeOnly,setup,
    PacketRowData.loop_nativeOnly,singleStage_nativeOnly,swap,vertices,Bool.and_self]

/-- All fetched PCs in the complete strict-side program carry the native opcode tag. -/
theorem strictSide_native (n b h K s : ℕ) : ∀ pc, (strictSide n b h K s).program.tag pc = .native :=
  Code.program_tag_native _ (strictSide_nativeOnly n b h K s)

variable (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)

/-- The complete public crossing list is invariant under changing private physical words. -/
theorem crossing_exterior (x z) (outside : D.KeepsExterior x z) :
    commonCrossings b D.axis D.pair D.select z (fun q => A.value q.1.val q.2) =
      commonCrossings b D.axis D.pair D.select D.supply (fun q => A.value q.1.val q.2) := by
  have packet (p : Packet n d blocks) : crossingStream b (D.select p) D.axis (z p) =
      crossingStream b (D.select p) D.axis (D.supply p) := by
    simp only [crossingStream_eq_keys]
    apply List.map_congr_left
    intro q _
    exact (outside p).2.2 (q.1,D.axis) q.2 (.inl rfl)
  simp only [commonCrossings,packet]

/-- Every true normal return produces the precise choices and memory of a physical
assignment agreeing with the incoming public words and the untouched side. -/
theorem strictSide_recover (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (ready : SideReady D A pub src r m)
    {es t mt} (run : Runs pub mac (strictSide n b h K s) r m es t mt) :
    ∃ x z, D.KeepsExterior x z ∧
      (∀ p, (D.body p).map Position.routed = ((D.withWords x z).body p).map Position.routed) ∧
      TraceOK es (rowChoices packetTrialValid (D.withWords x z).choices) es.length ∧
      traceCost es ≤ sideCost D A ∧ SideResult (D.withWords x z) A src r m t mt := by
  let bs := es.flatMap TeamRAM.Event.choices
  obtain ⟨x,z,outside,routed,tape⟩ := D.realize_tape (ChoiceTape.extend bs)
  let E := D.withWords x z
  have streams := crossing_exterior D A x z outside
  have inputs : SideReady E A pub src r m := {ready with crosses := streams ▸ ready.crosses}
  obtain ⟨fs,y,my,canon,tr,cost,post⟩ := strictSide_run E A pub mac src r m inputs
  obtain ⟨a,a',compat⟩ := ChoiceTape.compatible bs (ChoiceTape.offset D.privateWidth (packetTrials n d blocks))
  have agree := (congrArg (· ++ a) (tr.2.1.trans tape)).trans compat
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (strictSide_native n b h K s) canon run agree
  exact ⟨x,z,outside,routed,tr,cost,post⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamPrivateKeysNative
section
/-! # Equality with the private tape of the actual symbol-row dispatcher

Each strict side consumes the packet row's private choices. Both singleton
orientations of a strict pair use the shared stream. The diagonal program
consumes the selected singleton digits. The outer dispatcher concatenates
these words exactly in the public square-counter order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Physical Physical.Owned Scatter RoutingISA.Owned

variable {n d blocks b h K s : ℕ} {Team : Type*} {select : Packet n d blocks → Selector n K h}
variable {i : Fin (n+1)} {owner : Fin d → Team}

/-- The ordinary row-data constructors receive the payload lookup of the actual
distributed assignment. The two physical bank addresses are supplied at entry. -/
def Scatter.Assignment.bankData (f : Assignment.Choices b s select i owner) (packetBase singleBase : ℕ) :
    Padding.Banks.Data n d blocks b h K s :=
  ⟨i,packetBase,singleBase,select,Assignment.demands f,Assignment.supplies f,
    SingleRowData.extendSlots (fun z => Assignment.lookup f (.inl z))⟩

/-- Private bits of the native role executed on this directed view, at its real
selector and crossing addresses. -/
def Padding.Banks.Data.privateRowBits (A : Padding.Banks.Data n d blocks b h K s)
    (v : Fin d × Fin d) (sel cross : ℕ) : List Bool :=
  if lo : v.1 < v.2 then rowChoices packetTrialValid (A.packet ⟨v,lo⟩ false sel cross).choices
  else if hi : v.2 < v.1 then rowChoices packetTrialValid (A.packet ⟨v.swap,hi⟩ true sel cross).choices
  else
    let D := A.single v.1 v.2 sel cross
    rowChoices D.selected D.localBits

/-- The strict packet stage consumes exactly its ordered key values. -/
theorem Scatter.Assignment.strictRow_bits (f : Assignment.Choices b s select i owner)
    (packetBase singleBase : ℕ) (pair : Symbols d) (high : Bool) (sel cross : ℕ) :
    rowChoices packetTrialValid ((Assignment.bankData f packetBase singleBase).packet pair high sel cross).choices =
      (strictPrivateKeys select i b s pair high).map (Assignment.lookup f) := by
  rw [PacketRowData.rowChoices_eq_visits,strictPrivateKeys,List.map_flatMap]
  apply List.flatMap_congr
  intro p _
  exact packetPrivateKeys_choices b s select i p high f

/-- Raw private bits on any directed view are obtained by reading its genuine
physical keys. All invalid packet and singleton trials contribute zero bits. -/
theorem Scatter.Assignment.privateRowBits_eq (f : Assignment.Choices b s select i owner)
    (packetBase singleBase : ℕ) (v : Fin d × Fin d) (sel cross : ℕ) :
    (Assignment.bankData f packetBase singleBase).privateRowBits v sel cross =
      (rowPrivateKeys select i b s v).map (Assignment.lookup f) := by
  unfold Padding.Banks.Data.privateRowBits rowPrivateKeys
  by_cases lo : v.1 < v.2
  · rw [dite_eq_left lo,dite_eq_left lo]
    exact Assignment.strictRow_bits f _ _ _ _ _ _
  rw [dite_eq_right lo,dite_eq_right lo]
  by_cases hi : v.2 < v.1
  · rw [dite_eq_left hi,dite_eq_left hi]
    exact Assignment.strictRow_bits f _ _ _ _ _ _
  rw [dite_eq_right hi,dite_eq_right hi,SingleRowData.rowChoices_eq_visits]
  have same : v.1 = v.2 := (le_of_not_gt hi).antisymm (le_of_not_gt lo)
  simp only [Padding.Banks.Data.single,Scatter.Assignment.bankData,same,ite_true,List.map_map]
  apply List.map_congr_left
  intro z _
  exact SingleRowData.extendSlots_apply (fun key => Assignment.lookup f (.inl key)) z

/-- The bit callback indexed by the native outer counter. Out-of-range values
are immaterial to the finite scan. -/
def Padding.Banks.Data.privateTapeAt (A : Padding.Banks.Data n d blocks b h K s)
    (l : TeamRowPrepare.Layout) (q : ℕ) : List Bool :=
  if hq : q < d*d then A.privateRowBits (TeamRows.pairAt d ⟨q,hq⟩) (l.view q) (l.crossing q) else []

private theorem range_val (m : ℕ) : List.range m = (List.finRange m).map Fin.val := by
  apply List.ext_getElem <;> simp

/-- The bijection's raw word for each actual team equals the precise trace-bit
sequence used by the ordinary dispatcher and its native packet/singleton roles. -/
theorem Scatter.nativeWordsEquiv_teamRows [DecidableEq Team] (code : Team ↪ ℕ)
    (f : Assignment.Choices b s select i owner) (team : Team) (l : TeamRowPrepare.Layout)
    (dimension : l.d = d) (id : l.teamID = code team) (packetBase singleBase : ℕ) :
    (((nativeWordsEquiv b s select i owner) f).2 team).val =
      TeamRows.choices l (TeamRows.wordOwner (code ∘ owner))
        ((Assignment.bankData f packetBase singleBase).privateTapeAt l) := by
  rw [nativeWordsEquiv_private,teamPrivateKeys,List.map_flatMap,TeamRows.choices,dimension,range_val,List.flatMap_map]
  apply List.flatMap_congr
  intro q _
  let v := finProdFinEquiv.symm q
  have hw : TeamRows.wordOwner (code ∘ owner) (q.val/d) = code (owner v.1) := by
    have h : q.val/d < d := v.1.isLt
    rw [TeamRows.wordOwner,dite_eq_left h]
    rfl
  have ht : (Assignment.bankData f packetBase singleBase).privateTapeAt l q.val =
      (rowPrivateKeys select i b s v).map (Assignment.lookup f) := by
    rw [Padding.Banks.Data.privateTapeAt,dite_eq_left q.isLt]
    exact Assignment.privateRowBits_eq f ..
  change (teamBlock b s select i owner team q).map (Assignment.lookup f) =
    if TeamRows.wordOwner (code ∘ owner) (q.val/d) = l.teamID then _ else []
  simp only [hw,id,code.injective.eq_iff]
  by_cases ho : owner v.1 = team
  · rw [ite_eq_left ho,ht]
    exact congrArg (List.map (Assignment.lookup f)) (ite_eq_left ho)
  · rw [ite_eq_right ho]
    change (if owner v.1 = team then _ else []).map _ = []
    rw [ite_eq_right ho,List.map_nil]

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamPrivateKeysPath
section
/-! # Recovering the distributed cube assignment from all native team tapes

For fixed selectors, an arbitrary strict crossing suffix and arbitrary private
team tapes of their exact lengths have one joint physical realization. Repeating
this fiber equivalence over selectors yields a bijection on entire cube paths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Crossing Physical
open scoped Classical

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {owner : Fin d → Team}

/-- The common half of the complete native encoding uses exactly the actual
shared crossing streams of every strict unordered row. -/
theorem nativeWordsEquiv_shared (f : Assignment.Choices b s select i owner) (pair : Symbols d) :
    (((nativeWordsEquiv b s select i owner) f).1 pair).val =
      commonCrossings b i pair select (Assignment.supplies f) (fun z => Assignment.lookup f (.inl z)) :=
  choiceWordsEquiv_shared b s select i owner f pair

/-- Every choice of shared row words and chronological native team tapes of
the proper lengths has exactly one physical assignment on the routing fibers. -/
theorem existsUnique_dispatch_assignment (code : Team ↪ ℕ) (layouts : Team → TeamRowPrepare.Layout)
    (dimensions : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (packetBase singleBase : Team → ℕ) (common : StrictCrossWords b s select i)
    (localWords : TeamPrivateWords b s select i owner) :
    ∃! f : Assignment.Choices b s select i owner,
      (∀ pair, commonCrossings b i pair select (Assignment.supplies f) (fun z => Assignment.lookup f (.inl z)) =
        (common pair).val) ∧ ∀ t, TeamRows.choices (layouts t) (TeamRows.wordOwner (code ∘ owner))
          ((Assignment.bankData f (packetBase t) (singleBase t)).privateTapeAt (layouts t)) = (localWords t).val := by
  let e := nativeWordsEquiv b s select i owner
  have equiv (f : Assignment.Choices b s select i owner) :
      ((∀ pair, commonCrossings b i pair select (Assignment.supplies f) (fun z => Assignment.lookup f (.inl z)) =
        (common pair).val) ∧ ∀ t, TeamRows.choices (layouts t) (TeamRows.wordOwner (code ∘ owner))
        ((Assignment.bankData f (packetBase t) (singleBase t)).privateTapeAt (layouts t)) = (localWords t).val) ↔
      e f = (common,localWords) := by
    constructor
    · rintro ⟨shared,localEq⟩
      apply Prod.ext
      · funext pair
        exact Subtype.ext ((nativeWordsEquiv_shared f pair).trans (shared pair))
      · funext t
        exact Subtype.ext ((nativeWordsEquiv_teamRows code f t (layouts t) (dimensions t) (ids t)
          (packetBase t) (singleBase t)).trans (localEq t))
    · intro eq
      constructor
      · intro pair
        exact (nativeWordsEquiv_shared f pair).symm.trans (congrArg (fun x => (x.1 pair).val) eq)
      · intro t
        exact (nativeWordsEquiv_teamRows code f t (layouts t) (dimensions t) (ids t)
          (packetBase t) (singleBase t)).symm.trans (congrArg (fun x => (x.2 t).val) eq)
  exact ⟨e.symm (common,localWords),(equiv _).mpr (e.apply_symm_apply _),
    fun f hf => e.injective (((equiv f).mp hf).trans (e.apply_symm_apply _).symm)⟩

/-- Reindex the entire path: carry private host bits and selectors, then use the
actual common-row suffixes and arbitrary chronological words of the greedy
team owners for that selector tuple. -/
noncomputable def pathWordsEquiv {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    (N : Network D P bits) (cell : N.Site → Cell) (n d blocks b h K s : ℕ)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team) :
    Path N cell n d blocks b h K s ≃
      (∀ c, N.InsideAssignment cell c) ×
        ((u : Packet n d blocks → Selector n K h) ×
          StrictCrossWords b s u (chosen b s u) × TeamPrivateWords b s u (chosen b s u) (owners u)) :=
  (Assignment.adaptivePathEquiv N cell n d blocks b h K s owners).trans
    ((Equiv.refl _).prodCongr (Equiv.sigmaCongrRight fun u => nativeWordsEquiv b s u (chosen b s u) (owners u)))

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedDiagonalDispatch
section
/-! # The prepared equal-symbol callback in the real outer team scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Crossing Physical Physical.Owned Scatter Padding.Banks Tally TeamRowSources
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM

variable {w n d blocks b h K s power vertexBase stop actual claimed : ℕ}
variable {A : Data n d blocks b h K s} {l : TeamRowPrepare.Layout}
variable {pub : Arg → Word w} {original m : Memory w} {rows : Sym2 (Fin d) → Fin (n+1) → ℕ}

/-- The returned native row prepare is sufficient to execute the entire diagonal
callback. Its private word is exactly the ordinary outer dispatcher's row tape,
and its cursor and loop bounds refer to that very iteration. -/
theorem diagonalRole_dispatch_framed (mac : TeamOpcode.Macros w 8) (seed : Seed A l power pub original)
    (alloc : Allocation A l power vertexBase stop w) (g : Fin d) (r : Bank w) (room : vertexBase ≤ stop)
    (same : ∀ j ∈ source l power n, m j = original j)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m))
    (input : CheckImage (rowLayout A l power) (source l power n) n actual claimed rows original)
    (auth : passesLengths b s A.select (A.axis,rows))
    (space : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : d^(n+1) ≤ 2^w) (capFit : declarationCap n d blocks b h s < 2^w)
    (afterScratch : LocalRow.head (rowLayout A l power) n b h K s+8+h ≤ A.singleBase)
    (sourceSafe : ∀ x ∈ source l power n, LocalRow.Protected n h actual (LocalRow.head (rowLayout A l power) n b h K s) x) :
    let q := key (g,g)
    let D := A.single g g (l.view q) (l.crossing q)
    let scatter := A.rowMem g g (l.view q) (l.crossing q) m
    TraceRun pub mac (diagonalRole n b h K s) r m (A.privateTapeAt l q)
      (singleStageCost D + LocalRow.diagonalTicks n b h K s blocks A.axis g) (fun t mt =>
        (readings t 7 = readings r 7 ∧ readings t 22 = q ∧ readings t 23 = l.d*l.d ∧
        (∀ j : Fin (n+1), readings mt (actual+j.val) = rows (Sym2.mk g g) j) ∧
        (∀ x, A.BankWord x → mt x = scatter x) ∧ ∀ x ∈ source l power n, mt x = m x) ∧
        LocalRow.Return h actual (LocalRow.head (rowLayout A l power) n b h K s) (readings r) (readings scatter)
          (subtotals itemRow (crossCount b s A.select) A.axis (Sym2.mk g g)) (.ofWords t mt)) := by
  intro q D scatter
  have ready := diagonal_ready seed alloc g r room same prep
  have protect : OwnedStages.Protected (rowLayout A l power) n (pub 0).val (source l power n) := by
    change OwnedStages.Protected _ _ (readings pub 0) _
    rw [seed.frame]
    exact frame_protected
  have run := diagonalRole_run A pub mac (source l power n) r m g (l.view q) (l.crossing q) power l.header
    actual claimed rows ready.entry ready.selector ready.crossing ready.loaded protect ready.fields.1 ready.fields.2
    ready.labels ready.bank ready.room (fun t _ j hj => alloc.singleDest room (D.pair t).1 (D.pair t).2 hj)
    (input.transfer same) auth space labelsFit capFit afterScratch sourceSafe
  have klt : q < d*d := (finProdFinEquiv (g,g)).isLt
  have pair : pairAt d ⟨q,klt⟩ = (g,g) := finProdFinEquiv.symm_apply_apply (g,g)
  have tape : A.privateTapeAt l q = rowChoices D.selected D.localBits := by
    rw [Data.privateTapeAt,dite_eq_left klt,pair,Data.privateRowBits,dite_eq_right (lt_irrefl g),
      dite_eq_right (lt_irrefl g)]
  rw [tape]
  apply run.mono le_rfl
  rintro t mt ⟨checked,verified,banks,src⟩
  exact ⟨⟨checked.vertex,checked.cursor.trans prep.cursor,checked.bound.trans prep.bound,verified,banks,src⟩,checked⟩

/-- The private tape, loop cursors, checked row, bank update and retained immutable inputs of the actual diagonal callback. -/
theorem diagonalRole_dispatch (mac : TeamOpcode.Macros w 8) (seed : Seed A l power pub original)
    (alloc : Allocation A l power vertexBase stop w) (g : Fin d) (r : Bank w) (room : vertexBase ≤ stop)
    (same : ∀ j ∈ source l power n, m j = original j)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m))
    (input : CheckImage (rowLayout A l power) (source l power n) n actual claimed rows original)
    (auth : passesLengths b s A.select (A.axis,rows))
    (space : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : d^(n+1) ≤ 2^w) (capFit : declarationCap n d blocks b h s < 2^w)
    (afterScratch : LocalRow.head (rowLayout A l power) n b h K s+8+h ≤ A.singleBase)
    (sourceSafe : ∀ x ∈ source l power n, LocalRow.Protected n h actual (LocalRow.head (rowLayout A l power) n b h K s) x) :
    let q := key (g,g)
    let D := A.single g g (l.view q) (l.crossing q)
    let scatter := A.rowMem g g (l.view q) (l.crossing q) m
    TraceRun pub mac (diagonalRole n b h K s) r m (A.privateTapeAt l q)
      (singleStageCost D + LocalRow.diagonalTicks n b h K s blocks A.axis g) (fun t mt =>
        readings t 7 = readings r 7 ∧ readings t 22 = q ∧ readings t 23 = l.d*l.d ∧
        (∀ j : Fin (n+1), readings mt (actual+j.val) = rows (Sym2.mk g g) j) ∧
        (∀ x, A.BankWord x → mt x = scatter x) ∧ ∀ x ∈ source l power n, mt x = m x) := by
  exact (diagonalRole_dispatch_framed mac seed alloc g r room same prep input auth space labelsFit capFit
    afterScratch sourceSafe).mono le_rfl (fun _ _ out => out.1)

/-- The row checker and singleton scatter preserve every old directory word
above the singleton reservation, including words outside the immutable input set. -/
theorem diagonalRole_directory {u t : Bank w} {mt : Memory w} (g : Fin d) (sel cross : ℕ)
    (alloc : Allocation A l power vertexBase stop w)
    (space : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed)
    (afterScratch : LocalRow.head (rowLayout A l power) n b h K s+8+h ≤ A.singleBase)
    (ret : LocalRow.Return h actual (LocalRow.head (rowLayout A l power) n b h K s) (readings u)
      (readings (A.rowMem g g sel cross m)) (subtotals itemRow (crossCount b s A.select) A.axis (Sym2.mk g g))
      (.ofWords t mt)) {x : ℕ} (addr : vertexBase ≤ x) : mt x = m x := by
  let D := A.single g g sel cross
  have bank : actual+(n+1) ≤ (rowLayout A l power).bank :=
    space.beforeClaim.trans ((Nat.le_add_right ..).trans space.beforeBank)
  have desc := LocalRow.bank_le_head (rowLayout A l power) n b h K s
  have beyond := alloc.orderSingles.trans addr
  have base : A.singleBase ≤ x := (Nat.le_add_right ..).trans beyond
  have keep := ret.outside x ⟨.inr (by omega),.inr (afterScratch.trans base)⟩
  have changeMem : A.rowMem g g sel cross m x = m x := by
    rw [Data.rowMem,dite_eq_right (lt_irrefl g),dite_eq_right (lt_irrefl g)]
    exact D.final_outside m _ x (.inr beyond)
  exact (Fin.ext keep).trans changeMem

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedRun
section
/-! # Complete traversal and publication of the owned vertex directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM

/-- Vertices written for a strict endpoint role in one ordered symbol row. -/
def strictVertices (n d blocks : ℕ) := (2*blocks*(d.choose 2)^n)*2^n

/-- The number of vertex records belonging to the first `q` endpoint views of
this team's public traversal. -/
def vertexPrefix (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ) (n blocks q : ℕ) :=
  ∑ k ∈ Finset.range q, if owner (k/l.d) = l.teamID ∧ k/l.d ≠ k%l.d
    then strictVertices n l.d blocks else 0

/-- All counts and writes of the full owned-group evaluator, including initialization
from field 78 and publication of the computed vertex count in field 46. -/
theorem ownedGroups_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (n blocks b h K s : ℕ) (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ)
    (bits : ℕ → List Bool) (I : ℕ → Memory w → Prop) (base : ℕ) (r : Bank w) (m : Memory w)
    (fit : l.Fits w) (hf : readings pub 0 = l.frame) (start : I 0 m)
    (inventory : ∀ q mu, I q mu → l.Fields (readings mu) ∧ readings mu (l.frame+78) = base ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = owner g)
    (skip : ∀ q < l.d*l.d, owner (q/l.d) ≠ l.teamID → ∀ mu, I q mu → I (q+1) mu)
    (visit : ∀ q < l.d*l.d, owner (q/l.d) = l.teamID → ∀ u mu, I q mu →
      readings u 7 = base+3*vertexPrefix l owner n blocks q →
      TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu) →
      TraceRun pub mac (if q/l.d = q%l.d then diagonalRole n b h K s else strictRole n b h K s)
        u mu (bits q) (cost q) (fun t mt =>
          I (q+1) mt ∧ readings t 7 = readings u 7 +
            (if q/l.d = q%l.d then 0 else 3*strictVertices n l.d blocks) ∧
            readings t 22 = q ∧ readings t 23 = l.d*l.d)) :
    let N := l.d*l.d
    let count := vertexPrefix l owner n blocks N
    TraceRun pub mac (ownedGroups n b h K s) r m (choices l owner bits) (4+(ticks l owner cost+11))
      (fun t mt => readings t 7 = base+3*count ∧
        ∃ pre : Memory w, I N pre ∧ mt = publishVertexCount pre l.frame count) := by
  let J (q : ℕ) (p : Word w) (mu : Memory w) :=
    I q mu ∧ p.val = base+3*vertexPrefix l owner n blocks q
  have frameFit : l.frame+78 < 2^w := by have := fit.frameFit; omega
  have ptr := (inventory 0 m start).2.1
  have init := startVertices_run pub mac r m l.frame base hf frameFit ptr
  have stage (u : Bank w) (mu : Memory w) (hu : readings u 7 = base ∧ mu = m) :
      TraceRun pub mac (scan (strictRole n b h K s) (diagonalRole n b h K s)) u mu
        (choices l owner bits) (ticks l owner cost) (fun t mt =>
          J (l.d*l.d) (t 7) mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d) := by
    obtain ⟨hu,rfl⟩ := hu
    have initial : J 0 (u 7) mu := ⟨start,by simpa [vertexPrefix,readings] using hu⟩
    have publicWords q p mu' (hj : J q p mu') :
        l.Fields (readings mu') ∧ ∀ g < l.d, readings mu' (l.ownerBase+g) = owner g :=
      ⟨(inventory q mu' hj.1).1,(inventory q mu' hj.1).2.2⟩
    have miss (q : ℕ) (hq : q < l.d*l.d) (ho : owner (q/l.d) ≠ l.teamID) p mu' (hj : J q p mu') : J (q+1) p mu' := by
      refine ⟨skip q hq ho mu' hj.1,?_⟩
      simpa [vertexPrefix,Finset.sum_range_succ,ho] using hj.2
    have work (q : ℕ) (hq : q < l.d*l.d) (ho : owner (q/l.d) = l.teamID)
        (v : Bank w) (mv : Memory w) (hj : J q (v 7) mv)
        (ready : TeamRowPrepare.ReadyRow l (readings mv) q (.ofWords v mv)) :
        TraceRun pub mac (if q/l.d = q%l.d then diagonalRole n b h K s else strictRole n b h K s)
          v mv (bits q) (cost q) (Next l J q) := by
      apply (visit q hq ho v mv hj.1 hj.2 ready).mono le_rfl
      rintro z mz ⟨hi,h7,h22,h23⟩
      refine ⟨⟨hi,?_⟩,h22,h23⟩
      change readings z 7 = _
      have cur : readings v 7 = _ := hj.2
      by_cases hd : q/l.d = q%l.d <;>
        simp [h7,cur,vertexPrefix,Finset.sum_range_succ,ho,hd,Nat.mul_add,Nat.add_assoc]
    exact scan_run pub mac _ _ l owner cost bits J u mu fit hf initial publicWords miss work
  let N := l.d*l.d
  let count := vertexPrefix l owner n blocks N
  let post (t : Bank w) (mt : Memory w) := readings t 7 = base+3*count ∧
    ∃ pre : Memory w, I N pre ∧ mt = publishVertexCount pre l.frame count
  have next (u : Bank w) (mu : Memory w) (hu : readings u 7 = base ∧ mu = m) :=
    (stage u mu hu).seq (Q := post) (fun v mv hv =>
      (finishVertices_run pub mac v mv l.frame base count hf frameFit
        (inventory N mv hv.1.1).2.1 hv.1.2).mono le_rfl
          (fun t mt ht => ⟨ht.1.trans hv.1.2, mv,hv.1.1,ht.2⟩))
  simpa only [ownedGroups,Code.block,List.nil_append,List.append_nil,N,count,post]
    using init.seq next

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalSetup
section
/-! # Physical input of the complete owned-group traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Physical.Owned Scatter Padding.Banks TeamRowSources Tally
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}

/-- The decoded inputs, address bounds and delivered buffers at the entrance of
the evaluator. The resident buffers are needed only for strict views owned by the team. -/
structure PhysicalSetup (A : Data n l.d blocks b h K s) (owner : Fin l.d → ℕ)
    (power base stop actual claimed : ℕ) (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ)
    (pub : Arg → Word w) (m : Memory w) : Prop where
  seed : Seed A l power pub m
  allocation : Allocation A l power base stop w
  fits : l.Fits w
  fields : l.Fields (readings m)
  directory : readings m (l.frame+78) = base
  owners : ∀ g : Fin l.d, readings m (l.ownerBase+g.val) = owner g
  capacity : base+3*vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) ≤ stop
  image : CheckImage (rowLayout A l power) (source l power n) n actual claimed rows m
  authentic : passesLengths b s A.select (A.axis,rows)
  checker : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed
  labelsFit : l.d^(n+1) ≤ 2^w
  packetFit : packetTrials n l.d blocks*(h*s) < 2^w
  capFit : declarationCap n l.d blocks b h s < 2^w
  afterScratch : LocalRow.head (rowLayout A l power) n b h K s+8+h ≤ A.singleBase
  checkSafe : ∀ x ∈ source l power n, LocalRow.Protected n h actual (LocalRow.head (rowLayout A l power) n b h K s) x
  selectorWords : ∀ p : Symbols l.d, ∀ high : Bool, owner (oriented p high).1 = l.teamID →
    Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m
      (l.view (key (oriented p high))) (commonSelectors A.select A.axis p)
  crossingWords : ∀ p : Symbols l.d, ∀ high : Bool, owner (oriented p high).1 = l.teamID →
    Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m
      (l.view (key (oriented p high))+(commonSelectors A.select A.axis p).length)
      (commonCrossings b A.axis p A.select A.supply (fun z => A.value z.1.val z.2))

variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
variable {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {m mu : Memory w}

private theorem secondary {j : ℕ} (hj : j < 13) : l.header+j ∈ source l power n :=
  Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))

/-- Each preparation reads the same physical inventory even after earlier scatter and checker stores. -/
theorem source_inventory (fields : l.Fields (readings m)) (directory : readings m (l.frame+78) = base)
    (owners : ∀ g : Fin l.d, readings m (l.ownerBase+g.val) = owner g)
    (same : ∀ a ∈ source l power n, mu a = m a) :
    l.Fields (readings mu) ∧ readings mu (l.frame+78) = base ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = wordOwner owner g := by
  have fr (j : ℕ) (hj : j < 112) : readings mu (l.frame+j) = readings m (l.frame+j) :=
    congrArg Fin.val (same _ (primary hj))
  have hd (j : ℕ) (hj : j < 13) : readings mu (l.header+j) = readings m (l.header+j) :=
    congrArg Fin.val (same _ (secondary hj))
  refine ⟨⟨(fr _ (by decide)).trans fields.team,(fr _ (by decide)).trans fields.symbols,
    (fr _ (by decide)).trans fields.declaration,(fr _ (by decide)).trans fields.owners,
    (fr _ (by decide)).trans fields.views,(fr _ (by decide)).trans fields.spacing,
    (hd _ (by decide)).trans fields.axis,(hd _ (by decide)).trans fields.selectors⟩,
    (fr _ (by decide)).trans directory,?_⟩
  intro g hg
  have mem : l.ownerBase+g ∈ source l power n := Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hg _⟩)
  rw [wordOwner,dite_eq_left hg]
  exact (show readings mu (l.ownerBase+g) = readings m (l.ownerBase+g) from congrArg Fin.val (same _ mem)).trans
    (owners ⟨g,hg⟩)

/-- Inventory for the evaluator after the shared payload has been decoded. -/
theorem PhysicalSetup.inventory (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (same : ∀ a ∈ source l power n, mu a = m a) :
    l.Fields (readings mu) ∧ readings mu (l.frame+78) = base ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = wordOwner owner g :=
  source_inventory P.fields P.directory P.owners same

/-- No prefix of the chronological traversal requires more vertex records than its completed run. -/
theorem vertexPrefix_mono (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ) (n blocks : ℕ) :
    Monotone (vertexPrefix l owner n blocks) := by
  apply monotone_nat_of_le_succ
  intro q
  simp only [vertexPrefix,Finset.sum_range_succ]
  exact Nat.le_add_right ..

/-- The directory has room for the entire current strict view, including its last triple. -/
theorem strict_prefix_room (capacity : base+3*vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) ≤ stop)
    (p : Symbols l.d) (high : Bool) (owned : owner (oriented p high).1 = l.teamID) :
    let q := key (oriented p high)
    base+3*vertexPrefix l (wordOwner owner) n blocks q+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ stop := by
  intro q
  have hq : q < l.d*l.d := (finProdFinEquiv (oriented p high)).isLt
  have digits := key_digits (oriented p high)
  have ine : (oriented p high).1.val ≠ (oriented p high).2.val := by
    cases high <;> simp only [oriented,Bool.false_eq_true,ite_false,ite_true,Prod.fst_swap,Prod.snd_swap]
    · exact fun h => p.property.ne (Fin.ext h)
    · exact fun h => p.property.ne' (Fin.ext h)
  have ok : wordOwner owner (q/l.d) = l.teamID := by
    rw [digits.1]
    simpa only [wordOwner,dite_eq_left (oriented p high).1.isLt] using owned
  have distinct : q/l.d ≠ q%l.d := by rw [digits.1,digits.2]; exact ine
  have bound := Nat.add_le_add_left (Nat.mul_le_mul_left 3
    (vertexPrefix_mono l (wordOwner owner) n blocks hq)) base
  have leq := bound.trans capacity
  rw [show vertexPrefix l (wordOwner owner) n blocks (q+1) =
    vertexPrefix l (wordOwner owner) n blocks q+strictVertices n l.d blocks by
      simp [vertexPrefix,Finset.sum_range_succ,ok,distinct]] at leq
  simpa only [strictVertices,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc,Nat.mul_comm,Nat.mul_left_comm] using leq

/-- Directory room at a strict row of an authentic physical assignment. -/
theorem PhysicalSetup.strictRoom (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (p : Symbols l.d) (high : Bool) (owned : owner (oriented p high).1 = l.teamID) :
    let q := key (oriented p high)
    base+3*vertexPrefix l (wordOwner owner) n blocks q+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ stop :=
  strict_prefix_room P.capacity p high owned

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalReadback
section
/-! # Owned input banks after publishing the vertex directory

The team traversal establishes each incident input in the memory returned
by its row program. The final store to frame field 46 is below both scatter
banks, so the published memory retains the established inputs and all other
public source words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Padding.Banks TeamRowSources RoutingISA VPVNP.BurstRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}
variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ}
variable {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {m pre mt : Memory w}

/-- A physical row return extends the bank invariant at its actual ordinal.
The allocation separates the two banks and the frame bound supplies a nonzero
machine word width. -/
theorem PhysicalSetup.past_step (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (q : Fin (l.d*l.d)) (old : A.Past (l := l) owner q.val pre)
    (words : ∀ a, A.BankWord a →
      mt a = A.rowMem (pairAt l.d q).1 (pairAt l.d q).2 (l.view q.val) (l.crossing q.val) pre a) :
    A.Past (l := l) owner (q.val+1) mt := by
  have positive : 0 < w := by
    by_contra! zero
    have hz := Nat.eq_zero_of_le_zero zero
    have bound := P.fits.frameFit
    rw [hz] at bound
    simp at bound
  exact old.step q (l.view q.val) (l.crossing q.val)
    (A.separate_of_allocated P.allocation.orderPackets) positive words

private theorem afterFrame (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (a : ℕ) (word : A.BankWord a) : l.frame+112 ≤ a := by
  rcases word with ⟨z,rfl⟩ | ⟨p,j,rfl⟩
  · have lo : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
    exact (P.allocation.frame.trans lo).trans
      (show A.singleBase ≤ A.singleAddr z from (Nat.le_add_right ..).trans (Nat.le_add_right ..))
  · have lo : A.packetBase ≤ A.packetAddr p := Nat.le_add_right ..
    exact (P.allocation.frame.trans lo).trans (Nat.le_add_right ..)

/-- Publishing the count preserves every reserved packet or singleton word. -/
theorem PhysicalSetup.publish_bankWord (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (count a : ℕ) (word : A.BankWord a) :
    publishVertexCount pre l.frame count a = pre a := by
  apply publishVertexCount_other
  have lower := afterFrame P a word
  omega

/-- The actual count store preserves the established bank words at every prefix. -/
theorem PhysicalSetup.publish_past (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    {q : ℕ} (count : ℕ) (past : A.Past (l := l) owner q pre) :
    A.Past (l := l) owner q (publishVertexCount pre l.frame count) :=
  fun x owned passed => A.holds_of_words (P.publish_bankWord count) x (past x owned passed)

/-- After the last row and the count store, every physically owned endpoint
word or packet vertex can be read in the published memory. -/
theorem PhysicalSetup.publish_holds (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (count : ℕ) (past : A.Past (l := l) owner (l.d*l.d) pre)
    (x : View n l.d blocks (h*b)) (owned : owner (x.row A.axis).1 = l.teamID) :
    A.Holds (publishVertexCount pre l.frame count) x :=
  P.publish_past count past x owned (finProdFinEquiv (x.row A.axis)).isLt

/-- Read back all owned physical inputs and the complete vertex count from
the actual returned memory. The other immutable words agree with entry memory. -/
theorem PhysicalSetup.publish_readback (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (past : A.Past (l := l) owner (l.d*l.d) pre) (same : ∀ a ∈ source l power n, pre a = m a)
    (published : mt = publishVertexCount pre l.frame (vertexPrefix l (wordOwner owner) n blocks (l.d*l.d))) :
    (∀ x : View n l.d blocks (h*b), owner (x.row A.axis).1 = l.teamID → A.Holds mt x) ∧
    readings mt (l.frame+46) = vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) ∧
    (∀ a ∈ source l power n, a ≠ l.frame+46 → mt a = m a) := by
  subst mt
  have countFit : vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) < 2^w := by
    have cap := P.capacity
    have room := P.allocation.endFit
    omega
  exact ⟨P.publish_holds _ past,publishVertexCount_here pre l.frame _ countFit,
    fun a inside other => (publishVertexCount_other pre l.frame _ a other).trans (same a inside)⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end
