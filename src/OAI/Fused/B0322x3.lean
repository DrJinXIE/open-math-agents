-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0322x2
import OAI.Fused.B0197x1
import OAI.Fused.B0282x1b
import OAI.Fused.B0309x2
import OAI.Fused.B0261x0
import OAI.Fused.B0310
import OAI.Computability.BorderVNP.CubeTeamRowClock
import OAI.Fused.B0280x0

-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeVisitTeams
section
/-! # The full cube product from actual ordered team vertex lists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeVisits

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.VertexIndex
open FiniteDiagonal
open scoped Classical BigOperators
open private ordered_nodup from OAI.Fused.B0322x2

variable {n d : ℕ} {Team : Type*} [DecidableEq Team]

/-- The row appended at a true square-table ordinal when the team owns the first symbol. -/
noncomputable def teamRow (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) (q : Fin (d*d)) :
    List (Packet n d blocks × Vertex (n+1)) :=
  let v := TeamRows.pairAt d q
  if owner v.1=t then orderedRow axis blocks v.1 v.2 else []

/-- The exact list of vertices written by the team scan in successive directed row order. -/
noncomputable def teamList (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) :
    List (Packet n d blocks × Vertex (n+1)) :=
  (List.finRange (d*d)).flatMap (teamRow axis blocks owner t)

theorem mem_teamRow (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) (q : Fin (d*d))
    (pv : Packet n d blocks × Vertex (n+1)) :
    pv ∈ teamRow axis blocks owner t q ↔ key axis pv=TeamRows.pairAt d q ∧ owner (TeamRows.pairAt d q).1=t := by
  by_cases h : owner (TeamRows.pairAt d q).1=t <;> simp [teamRow,h,mem_orderedRow]

/-- The list is exhaustive on the true grouping-symbol ownership fiber. -/
theorem mem_teamList (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team)
    (pv : Packet n d blocks × Vertex (n+1)) :
    pv ∈ teamList axis blocks owner t ↔ owner (vertexLabel pv.1 pv.2 axis)=t := by
  simp only [teamList,List.mem_flatMap,List.mem_finRange,true_and,mem_teamRow]
  constructor
  · rintro ⟨q,keyEq,who⟩
    rwa [← keyEq,key_fst] at who
  · intro who
    let q := finProdFinEquiv (key axis pv)
    have keyEq : key axis pv=TeamRows.pairAt d q := (finProdFinEquiv.symm_apply_apply (key axis pv)).symm
    exact ⟨q,keyEq,by rwa [← keyEq,key_fst]⟩

/-- A packet vertex cannot reappear in a different directed row or at a different
dense rank in the same row. This includes the co-located case. -/
theorem teamList_nodup (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) :
    (teamList axis blocks owner t).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun q _ => ?_,(List.nodup_finRange (d*d)).imp ?_⟩
  · by_cases h : owner (TeamRows.pairAt d q).1=t
    · simpa only [teamRow,h,ite_true] using ordered_nodup axis blocks (TeamRows.pairAt d q).1 (TeamRows.pairAt d q).2
    · simp [teamRow,h]
  · intro q r ne
    exact List.disjoint_left.mpr fun pv hq hr => ne (finProdFinEquiv.symm.injective
      (((mem_teamRow ..).mp hq).1.symm.trans ((mem_teamRow ..).mp hr).1))

/-- The emitted ordinal is a bijective numbering of the true owned vertex fiber. -/
noncomputable def teamEquiv (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) :
    Fin (teamList axis blocks owner t).length ≃ {pv : Packet n d blocks × Vertex (n+1) // owner (vertexLabel pv.1 pv.2 axis)=t} := by
  let xs := teamList axis blocks owner t
  let f (j : Fin xs.length) : {pv : Packet n d blocks × Vertex (n+1) // owner (vertexLabel pv.1 pv.2 axis)=t} :=
    ⟨xs.get j,(mem_teamList ..).mp (List.get_mem xs j)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    exact (teamList_nodup axis blocks owner t).injective_get (congrArg Subtype.val h)
  · intro pv
    obtain ⟨j,hj⟩ := List.get_of_mem ((mem_teamList axis blocks owner t pv.val).mpr pv.property)
    exact ⟨j,Subtype.ext hj⟩

/-- Product over the genuine distributed directory, preserving every field entry
at the packet and vertex reached by its true native scan ordinal. -/
theorem team_product [Fintype Team] {R : Type*} [CommMonoid R]
    (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (val : Packet n d blocks × Vertex (n+1) → R) :
    (∏ t : Team, ∏ j : Fin (teamList axis blocks owner t).length, val ((teamList axis blocks owner t).get j)) =
      ∏ pv : Packet n d blocks × Vertex (n+1), val pv := by
  refine Eq.trans (Finset.prod_congr rfl (fun t _ => (teamEquiv axis blocks owner t).prod_comp (fun pv => val pv.val))) ?_
  exact Fintype.prod_fiberwise (fun pv : Packet n d blocks × Vertex (n+1) => owner (vertexLabel pv.1 pv.2 axis)) val

variable {b h K s D blocks : ℕ} {F Sing : Type*} [CommRing F] [Fintype Team]

/-- The scalar actually stored for each owned visit at a fully assigned post-cube term. -/
def selected (entry : TableEntry n b h K s → F) (a : CubeTerm (Packet n d blocks) Sing n b h K s D)
    (pv : Packet n d blocks × Vertex (n+1)) : F :=
  entry (Tally.packetEntry D b s (a.2.2.1 pv.1) pv.2 (a.2.1 pv.1) (a.2.2.2 pv.1))

/-- On the actual selected cube term, the native team products are exactly all the
selected vertex-table factors. The axis and owner can be the public greedy allocation
computed from this term's selectors. -/
theorem cube_product (axis : Fin (n+1)) (owner : Fin d → Team) (entry : TableEntry n b h K s → F)
    (a : CubeTerm (Packet n d blocks) Sing n b h K s D) :
    (∏ t : Team, ∏ j : Fin (teamList axis blocks owner t).length, selected entry a ((teamList axis blocks owner t).get j)) =
      cubeTermWeight (fun _ => entry) (fun _ _ => 1) a := by
  rw [team_product,Fintype.prod_prod_type]
  simp only [cubeTermWeight,one_mul]
  rfl

end FiniteEvaluator.CubeVisits

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedScatterRow
section
/-! # Native selected-packet scatter across a whole strict symbol row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned Physical.VertexIndex
open VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally Finset

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- Entry state of the physical strict-row packet loop. -/
structure Entry (r : Bank w) (m : Memory w) : Prop where
  /-- All fields of the ordinary mixed-radix trial iterator. -/
  scan : packetReady (blocks := blocks) D.axis D.pair D.stride D.base 0 (.ofWords r m)
  /-- Local side's grouping symbol. -/
  group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val
  /-- Grouping coordinate. -/
  axis : readings r 4 = D.axis.val
  /-- Number of remaining coordinates. -/
  dim : readings r 5 = n
  /-- Selector bit width. -/
  width : readings r 8 = selectorWidth n K h
  /-- Cardinality of the selector range. -/
  count : readings r 9 = Fintype.card (Selector n K h)
  /-- Next routed selector word. -/
  selector : r 36 = word w D.selector
  /-- Next routed crossing word. -/
  crossing : r 37 = word w D.crossing

/-- Full physical packet-row postcondition at a chronological trial prefix. -/
structure At (r₀ : Bank w) (m₀ : Memory w) (k : ℕ) (r : Bank w) (m : Memory w) : Prop where
  /-- Persistent low words, excluding the live trial cursor. -/
  low : ∀ j : Reg, j.val < 24 → j ≠ 18 → r j = r₀ j
  /-- Trial cursor. -/
  trial : readings r 18 = k
  /-- Routed selector cursor. -/
  selector : r 36 = word w (D.before m₀ k).sel
  /-- Routed crossing cursor. -/
  crossing : r 37 = word w (D.before m₀ k).cross
  /-- Actual complete memory image. -/
  memory : m = (D.before m₀ k).mem

private theorem bump {r₀ r : Bank w} {m₀ m : Memory w} {k : ℕ} (one : readings r 1 = 1)
    (trial : readings r 18 = k) (cap : k+1 < 2^w) (low : ∀ j : Reg, j.val < 24 → j ≠ 18 → r j = r₀ j)
    (sel : r 36 = word w (D.before m₀ (k+1)).sel) (cross : r 37 = word w (D.before m₀ (k+1)).cross)
    (hm : m = (D.before m₀ (k+1)).mem) : D.At r₀ m₀ (k+1) (bumpBank r 18) m := by
  have fits : (r 18).val + (r 1).val < 2^w := by
    change readings r 18 + readings r 1 < _
    rwa [trial,one]
  refine ⟨fun j hj hn => (Function.update_of_ne hn ..).trans (low j hj hn),?_,sel,cross,hm⟩
  change ((Function.update r 18 (r 18 + r 1)) 18).val = k+1
  rw [Function.update_self,Fin.val_add_eq_of_add_lt fits]
  exact congrArg₂ Nat.add trial one

/-- Actual trial preparation, selector copying and validation, owner dispatch, and private
or routed stores for every selected packet of the row. The only nondeterministic bits are
the assigned local demands and internal supplies, in their native chronological order. -/
theorem scatterRow_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r₀ : Bank w) (m₀ : Memory w) (entry : D.Entry r₀ m₀)
    (prepared : D.PreparedRow src m₀) (positive : 0 < D.stride)
    (width : selectorWidth n K h ≤ D.stride)
    (allocation : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ 2^w)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) :
    TraceRun pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) r₀ m₀
      (rowChoices packetTrialValid D.choices)
      ((∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then ownedPacketCost n b h K s else 1))+1)
      (D.At r₀ m₀ (packetTrials n d blocks)) := by
  let N := packetTrials n d blocks
  let I := D.At r₀ m₀
  let addr (t : Fin N) := D.base + trialPacketIndex d ((d*d)^D.axis.val) blocks D.pair.val.1.val D.pair.val.2.val t.val * D.stride
  let P (t : Fin N) (r : Bank w) (m : Memory w) := I t.val r m ∧
    readings r 24 = addr t ∧ readings r 25 = t.val/blocks%2 ∧ readings r 40 = if packetTrialValid t then 1 else 0
  obtain ⟨r0,r1,r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19⟩ := entry.scan
  have cap : N < 2^w := by change packetTrials n d blocks < _; rw [← r19]; exact (r₀ 19).isLt
  have regs k r m (hi : I k r m) : readings r 18 = k ∧ readings r 19 = N :=
    ⟨hi.trial,(congrArg Fin.val (hi.low 19 (by decide) (by decide))).trans r19⟩
  have space (t : Fin N) : addr t + D.stride ≤ 2^w := by
    have le := Nat.mul_le_mul_right D.stride (Nat.succ_le_of_lt (trialPacketIndex_lt D.axis D.pair t))
    rw [Nat.succ_mul] at le
    dsimp only [addr]
    omega
  have prepare (t : Fin N) r m (hi : I t.val r m) :
      TraceRun pub mac (packetCandidate n) r m [] (6*n+19) (P t) := by
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (hi.low j hj hn)
    have prep := packetCandidate_run pub mac r m D.axis D.pair t
      ((low 0 (by decide) (by decide)).trans r0) ((low 1 (by decide) (by decide)).trans r1)
      ((low 2 (by decide) (by decide)).trans r2) ((low 10 (by decide) (by decide)).trans r10)
      ((low 11 (by decide) (by decide)).trans r11) ((low 12 (by decide) (by decide)).trans r12)
      ((low 13 (by decide) (by decide)).trans r13) ((low 14 (by decide) (by decide)).trans r14)
      ((low 15 (by decide) (by decide)).trans r15) ((low 16 (by decide) (by decide)).trans r16)
      ((low 17 (by decide) (by decide)).trans r17) hi.trial positive
      ((Nat.lt_add_of_pos_right positive).trans_le (space t))
    apply (packetCandidate_traced prep).mono le_rfl
    rintro y my ⟨⟨base,ori,_,flag,keep,mem⟩,sel,cross⟩
    exact ⟨⟨fun j hj hn => (Fin.ext (keep j hj)).trans (hi.low j hj hn),(keep 18 (by decide)).trans hi.trial,
      sel.trans hi.selector,cross.trans hi.crossing,(funext fun j => Fin.ext (congrFun mem j)).trans hi.memory⟩,base,ori,flag⟩
  have flag t r m (hp : P t r m) : r 40 = r 1 ↔ packetTrialValid t := by
    obtain ⟨hi,_,_,flag⟩ := hp
    have unit : readings r 1 = 1 := (congrArg Fin.val (hi.low 1 (by decide) (by decide))).trans r1
    rw [Fin.ext_iff]
    change readings r 40 = readings r 1 ↔ _
    by_cases h : packetTrialValid t <;> simp [flag,unit,h]
  have visit (t : Fin N) (ok : packetTrialValid t) r m (hp : P t r m) :
      TraceRun pub mac (ownedPacket n b h K s) r m (D.choices t) (ownedPacketCost n b h K s)
        (fun y my => I (t.val+1) (bumpBank y 18) my) := by
    obtain ⟨hi,base,ori,_⟩ := hp
    let p := D.packet t ok
    let c := D.cursor p (D.before m₀ t.val)
    obtain ⟨_,row,orient,rank⟩ := OwnedVertex.selected_fields D.axis D.pair t ok
    have eqRow : p.1.1 D.axis = D.pair := row
    have eqBase : addr t = c.dest := congrArg (fun k => D.base+k*D.stride) rank
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (hi.low j hj hn)
    have grp : readings r 3 = (groupSymbol p D.axis D.high).val := by
      rw [groupSymbol,eqRow]
      exact (low 3 (by decide) (by decide)).trans entry.group
    have upper : readings r 15 = (p.1.1 D.axis).val.2.val :=
      (low 15 (by decide) (by decide)).trans (r15.trans ((congrArg (fun q : Symbols d => q.val.2.val) eqRow).symm))
    have fields : OwnerInput (K := K) (h := h) p D.axis D.high r :=
      ⟨upper,ori.trans orient.symm,grp,(low 4 (by decide) (by decide)).trans entry.axis,
        (low 5 (by decide) (by decide)).trans entry.dim,(low 8 (by decide) (by decide)).trans entry.width,
        (low 9 (by decide) (by decide)).trans entry.count⟩
    have ready := prepared_congr _ _ _ m
      (fun j hj => (congrFun hi.memory j).trans (D.before_source m₀ prepared t.val j hj)) (prepared t ok)
    obtain ⟨pre,after⟩ := ready.split
    have room : c.dest+selectorWidth n K h ≤ 2^w := eqBase ▸ (Nat.add_le_add_left width _).trans (space t)
    obtain ⟨y,es,run,trace,cost,final,keep⟩ := ownedPacket_run (pub := pub) (mac := mac) src p D.axis D.high (D.select p)
      c r m fields hi.selector hi.crossing (base.trans eqBase) fit room pre (D.demand p) (D.supply p) after
    rw [ownedPacket_advance] at final
    refine ⟨es,y,_,run,by simpa only [choices,ok,dite_true,body,p] using trace,cost,?_⟩
    apply D.bump ((congrArg Fin.val (keep 1 (by decide))).trans ((low 1 (by decide) (by decide)).trans r1))
      ((congrArg Fin.val (keep 18 (by decide))).trans hi.trial) ((Nat.succ_le_of_lt t.isLt).trans_lt cap)
      (fun j hj hn => (keep j (by omega)).trans (hi.low j hj hn))
    · rw [D.before_visit m₀ t ok]
      exact final.1
    · rw [D.before_visit m₀ t ok]
      exact final.2.1
    · rw [D.before_visit m₀ t ok,selectors_advance,hi.memory]
      rfl
  have skip (t : Fin N) (no : ¬packetTrialValid t) r m (hp : P t r m) : I (t.val+1) (bumpBank r 18) m := by
    have hi := hp.1
    apply D.bump ((congrArg Fin.val (hi.low 1 (by decide) (by decide))).trans r1) hi.trial
      ((Nat.succ_le_of_lt t.isLt).trans_lt cap) hi.low
    · simpa only [D.before_skip m₀ t no] using hi.selector
    · simpa only [D.before_skip m₀ t no] using hi.crossing
    · simpa only [D.before_skip m₀ t no] using hi.memory
  exact traceRow_run (packetCandidate n) (ownedPacket n b h K s) (6*n+19) packetTrialValid D.choices
    (fun _ => ownedPacketCost n b h K s) I P regs prepare flag visit skip r₀ m₀
    ⟨fun _ _ _ => rfl,r18,entry.selector,entry.crossing,rfl⟩

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPacketTape
section
/-! # Realizing a complete chronological choice tape on a fixed packet row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase
open DiagonalResidueRAM Tally ChoiceTape

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- Replace just the bit assignments while retaining the selected ranks and physical layout. -/
def withWords (x : Packet n d blocks → Ends n → Fin (h*b) → Bool)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (D.select p).2 e) → Bool) :=
  { D with demand := x, supply := z }

/-- Both routed input cursors depend only on the public selectors, even if every private bit
is changed. -/
theorem withWords_cursors (x z) (m : Memory w) (k : ℕ) :
    ((D.withWords x z).before m k).sel = (D.before m k).sel ∧
    ((D.withWords x z).before m k).cross = (D.before m k).cross := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [before,before]
    change (match RoutingISA.OwnedVertex.packetAtNat D.axis D.pair k with
      | none => _ | some p => (D.withWords x z).visit p _).sel = _ ∧ _
    split <;> simp_all [visit,withWords,crossLength]

/-- Recovered private fields still meet the initial source conditions as long as every routed
position agrees with its original requirement. -/
theorem prepared_withWords {src : Set ℕ} (m : Memory w) (ready : D.PreparedRow src m) (x z)
    (routed : ∀ p, (D.body p).map Position.routed = ((D.withWords x z).body p).map Position.routed) :
    (D.withWords x z).PreparedRow src m := by
  intro t ok
  let p := D.packet t ok
  have same : (D.withWords x z).cursor p ((D.withWords x z).before m t.val) = D.cursor p (D.before m t.val) := by
    unfold cursor
    rw [(D.withWords_cursors x z m t.val).1,(D.withWords_cursors x z m t.val).2]
    rfl
  change Prepared src (selectorPositions (D.select p) ++ (D.withWords x z).body p)
    ((D.withWords x z).cursor p ((D.withWords x z).before m t.val)) m
  rw [same]
  exact (ready t ok).of_routed (by simp only [List.map_append,routed,p])

/-- Count the private digit slots of the packet at each actual candidate. -/
def privateWidth (t : Fin (packetTrials n d blocks)) :=
  if ok : packetTrialValid t then
    let p := D.packet t ok
    privateCount (bodyModes b s (D.select p) D.axis (ownerBit D.axis p.1.2 D.high))
  else 0

/-- Bit fields off the visited row or off its owned side retain their original assignments.
In particular, all incoming crossing supplies are preserved. -/
def KeepsExterior (x : Packet n d blocks → Ends n → Fin (h*b) → Bool)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (D.select p).2 e) → Bool) : Prop :=
  ∀ p, (p.1.1 D.axis ≠ D.pair → x p = D.demand p ∧ z p = D.supply p) ∧
    (∀ e j, finTwoEquiv ((if e.2 then stop e.1 else start e.1) D.axis) ≠ ownerBit D.axis p.1.2 D.high →
      x p e j = D.demand p e j) ∧
    (∀ e j, e.2 = D.axis ∨ finTwoEquiv (e.1 D.axis) ≠ ownerBit D.axis p.1.2 D.high → z p e j = D.supply p e j)

/-- Every prescribed tape admits a physical demand/supply assignment whose native row consumes
its entire predicted prefix. Unvisited or non-owned values stay fixed. -/
theorem realize_tape (tape : ℕ → Bool) :
    ∃ x z, D.KeepsExterior x z ∧
      (∀ p, (D.body p).map Position.routed = ((D.withWords x z).body p).map Position.routed) ∧
      rowChoices packetTrialValid (D.withWords x z).choices =
        segment tape 0 (offset D.privateWidth (packetTrials n d blocks)) := by
  classical
  let modes (p : Packet n d blocks) := bodyModes b s (D.select p) D.axis (ownerBit D.axis p.1.2 D.high)
  let rank (p : Packet n d blocks) (hp : p.1.1 D.axis = D.pair) :=
    ((packetRowEquiv D.axis D.pair).symm ⟨p,hp⟩).val
  let rect (p : Packet n d blocks) := bodyPositions (b := b) (s := s) (D.select p) D.axis (ownerBit D.axis p.1.2 D.high)
  have draw (p : Packet n d blocks) :
      ∃ x z, (p.1.1 D.axis ≠ D.pair → x = D.demand p ∧ z = D.supply p) ∧
        (∀ e j, finTwoEquiv ((if e.2 then stop e.1 else start e.1) D.axis) ≠ ownerBit D.axis p.1.2 D.high →
          x e j = D.demand p e j) ∧
        (∀ e j, e.2 = D.axis ∨ finTwoEquiv (e.1 D.axis) ≠ ownerBit D.axis p.1.2 D.high → z e j = D.supply p e j) ∧
        (D.body p).map Position.routed = (rect p x z).map Position.routed ∧
        ∀ hp : p.1.1 D.axis = D.pair, (rect p x z).map Position.digit =
          fill tape (offset D.privateWidth (rank p hp).val) (modes p) := by
    by_cases hp : p.1.1 D.axis = D.pair
    · have read := fill_spec tape (offset D.privateWidth (rank p hp).val) (modes p)
      obtain ⟨x,z,ds,hx,hz,agree⟩ := bodyDigits_recover (D.select p) D.axis (ownerBit D.axis p.1.2 D.high)
        _ read.1 (D.demand p) (D.supply p)
      exact ⟨x,z,fun no => (no hp).elim,hx,hz,agree,fun _ => ds⟩
    · exact ⟨_,_,fun _ => ⟨rfl,rfl⟩,fun _ _ _ => rfl,fun _ _ _ => rfl,rfl,fun h => (hp h).elim⟩
  choose x z unchanged hx hz routed digits using draw
  refine ⟨x,z,fun p => ⟨unchanged p,hx p,hz p⟩,routed,?_⟩
  apply row_segment
  intro t
  by_cases ok : packetTrialValid t
  · let p := D.packet t ok
    have hp : p.1.1 D.axis = D.pair := (packetRowEquiv D.axis D.pair ⟨t,ok⟩).property
    have inv : rank p hp = t := congrArg Subtype.val ((packetRowEquiv D.axis D.pair).symm_apply_apply ⟨t,ok⟩)
    have hd := digits p hp
    rw [inv] at hd
    rw [ite_eq_left ok,choices,dite_eq_left ok,privateWidth,dite_eq_left ok]
    change ((rect p (x p) (z p)).map Position.digit).flatMap Digit.choices = segment tape _ (privateCount (modes p))
    rw [hd,(fill_spec ..).2]
  · simp [ok,privateWidth,ChoiceTape.segment]

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRowSelectors
section
/-! # Reading packet selectors after the packet and singleton scatters

Distinct packets occupy disjoint consecutive banks at their global indices.
The singleton array is a separate reservation. Thus the vertex-directory
pass can validate the actual stored selectors after all three scatter passes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM Tally
open RoutingISA.OwnedVertex (bankAt)

namespace PacketRowData

variable {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s)

private theorem visit_other (p q : Packet n d blocks) (different : p ≠ q) (z : State w)
    (stride : bankWidth n b h K s ≤ D.stride) (j : Fin (selectorWidth n K h)) :
    (D.visit q z).mem (bankAt D.base D.stride p+j.val) = z.mem (bankAt D.base D.stride p+j.val) := by
  let addr := bankAt D.base D.stride p+j.val
  let dst := bankAt D.base D.stride q
  have len : (D.body q).length = bodyWidth n b h s := List.length_ofFn
  have span : selectorWidth n K h+bodyWidth n b h s ≤ D.stride := by
    simpa [bankWidth,supplyBase,bodyWidth,Nat.add_assoc] using stride
  have out : addr < dst ∨ dst+selectorWidth n K h+bodyWidth n b h s ≤ addr := by
    have ne : packetIndex p ≠ packetIndex q := fun e => different (packetIndex_injective e)
    rcases lt_or_gt_of_ne ne with low | high
    · have step := Nat.mul_le_mul_right D.stride low
      change (packetIndex p+1)*D.stride ≤ _ at step
      rw [Nat.add_mul,one_mul] at step
      dsimp only [addr,dst,bankAt]
      exact Or.inl (by have := j.isLt; omega)
    · have step := Nat.mul_le_mul_right D.stride high
      change (packetIndex q+1)*D.stride ≤ _ at step
      rw [Nat.add_mul,one_mul] at step
      dsimp only [addr,dst,bankAt]
      exact Or.inr (by omega)
  change image (D.body q) (dst+selectorWidth n K h) (image (selectorPositions (D.select q)) dst z.mem)
    addr = z.mem addr
  rw [image_outside _ _ _ (by rw [len]; omega)]
  apply image_outside
  have length : (selectorPositions (D.select q)).length = selectorWidth n K h := List.length_ofFn
  rw [length]; omega

/-- The final packet-bank prefix holds each physical selector after all other
packets have written their (disjoint) data rectangles. -/
theorem final_stored (m : Memory w) (positive : 1 < 2^w) (stride : bankWidth n b h K s ≤ D.stride)
    (p : Packet n d blocks) (row : p.1.1 D.axis = D.pair) :
    SelectorRead.Stored (readings (D.before m (packetTrials n d blocks)).mem)
      (bankAt D.base D.stride p) (D.select p) := by
  let t := (packetRowEquiv D.axis D.pair).symm ⟨p,row⟩
  have he : D.packet t.val t.property = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
  let base := bankAt D.base D.stride p
  have initial : SelectorRead.Stored (readings (D.before m (t.val.val+1)).mem) base (D.select p) := by
    rw [D.before_visit m t.val t.property,he]
    intro j
    have original := selectorImage_stored (D.before m t.val.val).mem base (D.select p) positive j
    have lower : base+j.val < base+selectorWidth n K h := Nat.add_lt_add_left j.isLt _
    change (image (D.body p) (base+selectorWidth n K h)
      (image (selectorPositions (D.select p)) base (D.before m t.val.val).mem) (base+j.val)).val = _
    rw [image_outside _ _ _ (.inl lower)]
    exact original
  have keep {k : ℕ} (lo : t.val.val+1 ≤ k) (hi : k ≤ packetTrials n d blocks) :
      SelectorRead.Stored (readings (D.before m k).mem) base (D.select p) := by
    induction lo with
    | refl => exact initial
    | @step l prev ih =>
      let u : Fin (packetTrials n d blocks) := ⟨l,hi⟩
      by_cases ok : packetTrialValid u
      · rw [D.before_visit m u ok]
        have diff : p ≠ D.packet u ok := by
          intro eqn
          have er : packetRowEquiv D.axis D.pair t = packetRowEquiv D.axis D.pair ⟨u,ok⟩ :=
            Subtype.ext (he.trans eqn)
          have ev := congrArg (fun x : {t : Fin (packetTrials n d blocks) // packetTrialValid t} => x.val.val)
            ((packetRowEquiv D.axis D.pair).injective er)
          change t.val.val = l at ev
          exact Nat.not_succ_le_self l (ev ▸ prev)
        intro j
        exact (congrArg Fin.val (D.visit_other p _ diff _ stride j)).trans (ih (by omega) j)
      · rw [D.before_skip m u ok]
        exact ih (by omega)
  exact keep t.val.isLt le_rfl

end PacketRowData

namespace SingleRowData

variable {n d len w : ℕ} (D : SingleRowData n d len)

/-- Singleton writes leave every earlier-addressed packet word unchanged, at
every intermediate trial as well as at the end of the oriented row. -/
theorem before_below_bank (m : Memory w) (k addr : ℕ) (below : addr < D.bank) :
    (D.before m k).2 addr = m addr := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < singlePairTrials n d
    · let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
      by_cases yes : D.selected t
      · rw [D.before_visit m t yes]
        exact (image_outside _ _ _ (.inl (below.trans_le (Nat.le_add_right _ _)))).trans ih
      · rw [D.before_skip m t yes]
        exact ih
    · simpa only [before,hk,dite_false] using ih

end SingleRowData

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamScatterRowClock
section
/-! # Team clock for the actual native packet and singleton scatter loops -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Physical.Owned Finset

variable {n d : ℕ}

/-- Exact packet-row tick allowance from `PacketRowData.scatterRow_run`. -/
def packetTicks (n d blocks b h K s : ℕ) :=
  (∑ t : Fin (packetTrials n d blocks), (6*n+22 +
    if packetTrialValid t then Scatter.ownedPacketCost n b h K s else 1)) + 1

/-- Exact ordered singleton-row tick allowance from `SingleRowData.scatterRow_run`. -/
def singleTicks (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  (∑ t : Fin (singlePairTrials n d), (6*n+20 + if singleTrialValid i u v t then
    Scatter.startSingle.slots+5*(blocks*width)+2 else 1)) + 1

/-- One owned role in an unordered row. A strict row scatters its packet
sides and both orientations of its singleton intervals. -/
def scatterRoleTicks (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  if u = v then singleTicks blocks (h*b) i u v else
    packetTicks n d blocks b h K s + singleTicks blocks (h*b) i u v + singleTicks blocks (h*b) i v u

/-- Coefficient on the fixed-cost trial preparation in an owned row. -/
def scatterProbe (n : ℕ) := 2*(6*n+22+Scatter.startSingle.slots)+3

/-- Work factor for a raw packet wire or an actual singleton bit. -/
def scatterBit (n b h K s : ℕ) := max (4^n*(6*n+23+Scatter.ownedPacketCost n b h K s)) 5

private theorem packetCount_strict (blocks : ℕ) (i : Fin (n+1)) (sym : Symbols d) :
    packetCount blocks i sym.val.1 sym.val.2 =
      Fintype.card {p : Packet n d blocks // p.1.1 i = sym} :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun _ => packet_itemRow_eq_iff (width := 0) i sym _)

/-- Padded candidate work in a strict packet row is proportional to its physical packet count. -/
theorem packetTicks_le (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) (hne : u ≠ v) :
    packetTicks n d blocks b h K s ≤
      scatterBit n b h K s * packetCount blocks i u v + 1 := by
  let C := 6*n+23+Scatter.ownedPacketCost n b h K s
  have count : packetTrials n d blocks ≤ 4^n * packetCount blocks i u v := by
    rcases lt_or_gt_of_ne hne with huv | hvu
    · let sym : Symbols d := ⟨(u,v),huv⟩
      rw [packetCount_strict blocks i sym]
      exact packetTrials_le_four_pow_card i sym
    · let sym : Symbols d := ⟨(v,u),hvu⟩
      have swap : packetCount blocks i u v = packetCount blocks i v u := by
        unfold packetCount
        rw [show Sym2.mk u v = Sym2.mk v u from Sym2.eq_swap]
      rw [swap,packetCount_strict blocks i sym]
      exact packetTrials_le_four_pow_card i sym
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _ : Fin (packetTrials n d blocks), C := sum_le_sum fun t _ => by dsimp [C]; split <;> omega
    _ = packetTrials n d blocks*C := by simp
    _ ≤ (4^n*packetCount blocks i u v)*C := Nat.mul_le_mul_right _ count
    _ = (4^n*C)*packetCount blocks i u v := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (le_max_left ..)

private def singleProbe (n : ℕ) := 6*n+22+Scatter.startSingle.slots

/-- Only the valid ordered singleton families consume any per-bit ticks. -/
theorem singleTicks_le_trials (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :
    singleTicks blocks width i u v ≤ (6*n+22+Scatter.startSingle.slots)*(d^n)^2 +
      5*Fintype.card (SingleScan blocks width i u v) + 1 := by
  let good := singleTrialValid i u v
  have bits : (∑ t : Fin (singlePairTrials n d), if good t then 5*(blocks*width) else 0) =
      5*Fintype.card (SingleScan blocks width i u v) := by
    rw [← sum_filter, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype]
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,good]
    ring
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ t : Fin (singlePairTrials n d), (singleProbe n + if good t then 5*(blocks*width) else 0) :=
      sum_le_sum fun t _ => by
        by_cases h : good t <;> simp [singleProbe,show good t = singleTrialValid i u v t from rfl] at h ⊢ <;> simp [h] <;> omega
    _ = singleProbe n * singlePairTrials n d + 5*Fintype.card (SingleScan blocks width i u v) := by
      rw [sum_add_distrib,bits]; simp [Nat.mul_comm]
    _ = _ := by rw [pow_two]; rfl

/-- Concrete row callbacks used by the scatter code satisfy the generic physical-row budget. -/
theorem scatterRoleTicks_le_trials (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) (positive : 0 < h*b) :
    scatterRoleTicks blocks b h K s i u v ≤
      scatterProbe n*(d^n)^2 + scatterBit n b h K s*rowRaw blocks (h*b) i u v := by
  let Z := (d^n)^2
  let C := scatterBit n b h K s
  let B := singleProbe n
  have zpos : 1 ≤ Z := pow_pos (pow_pos (Nat.zero_lt_of_lt u.isLt) _) _
  have cb : 5 ≤ C := le_max_right ..
  have pw : 0 < 2^n*(h*b) := Nat.mul_pos (pow_pos (by decide) _) positive
  let count := packetCount blocks i u v
  have wire := Nat.le_mul_of_pos_right count pw
  have cover := Nat.mul_le_mul_left C wire
  have probeEq : scatterProbe n*Z = 2*(B*Z)+3*Z := by dsimp [scatterProbe,B,singleProbe]; ring
  have h1 := singleTicks_le_trials blocks (h*b) i u v
  change singleTicks blocks (h*b) i u v ≤ B*Z+5*Fintype.card (SingleScan blocks (h*b) i u v)+1 at h1
  by_cases diag : u = v
  · subst v
    have hd : Fintype.card (SingleScan blocks (h*b) i u u) = singleCount blocks (h*b) i u u :=
      Fintype.card_congr (singleDiagRowEquiv blocks (h*b) i u)
    rw [hd] at h1
    have bits := Nat.mul_le_mul_right (singleCount blocks (h*b) i u u) cb
    simp only [scatterRoleTicks,ite_true,rowRaw,Nat.mul_add]
    change _ ≤ scatterProbe n*Z + (C*(_*_) + C*_)
    rw [probeEq]
    omega
  · have h2 := singleTicks_le_trials blocks (h*b) i v u
    change singleTicks blocks (h*b) i v u ≤ B*Z+5*Fintype.card (SingleScan blocks (h*b) i v u)+1 at h2
    have hc : Fintype.card (SingleScan blocks (h*b) i u v) + Fintype.card (SingleScan blocks (h*b) i v u) =
        singleCount blocks (h*b) i u v := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (singleStrictRowEquiv blocks (h*b) i u v diag)
    have bits : 5*Fintype.card (SingleScan blocks (h*b) i u v) + 5*Fintype.card (SingleScan blocks (h*b) i v u) ≤
        C*singleCount blocks (h*b) i u v := by
      rw [← Nat.mul_add,hc]
      exact Nat.mul_le_mul_right _ cb
    have pack := packetTicks_le blocks b h K s i u v diag
    change packetTicks n d blocks b h K s ≤ C*count+1 at pack
    simp only [scatterRoleTicks,diag,ite_false,rowRaw,Nat.mul_add]
    change _ ≤ scatterProbe n*Z + (C*(count*_) + C*_)
    rw [probeEq]
    omega

/-- The full-label preparation bound follows from the smaller exact two-tail bound. -/
theorem scatterRoleTicks_le (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) (positive : 0 < h*b) :
    scatterRoleTicks blocks b h K s i u v ≤
      scatterProbe n*(d^(n+1))^2 + scatterBit n b h K s*rowRaw blocks (h*b) i u v := by
  have hd : d^n ≤ d^(n+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt u.isLt)
  exact (scatterRoleTicks_le_trials blocks b h K s i u v positive).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)) _)

/-- The exact owned-role scatter work of a native team is within the paper's local clock. -/
theorem scatterTeamClock_le_exterior {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (X overhead s : ℕ) (positive : 0 < h*b)
    (cap : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    teamClock (fun u : Fin l.groups => mem (teams.owners+u.val)) team.val overhead (scatterRoleTicks blocks b h K s D.1) ≤
      (overhead+scatterProbe n)*(l.groups^(n+1))^4 + scatterBit n b h K s*(1000000*X/256) :=
  teamClock_le_exterior result image team X overhead _ _ _ (fun u v => scatterRoleTicks_le _ _ _ _ _ _ u v positive) cap

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamNativeRowClock
section
/-! # Whole-team clock for scatter, declared-row tally and vertex emission

All three phases traverse the same physical row. The fixed-format packet
callbacks and the singleton bit tally have bounded costs per scatter trial.
The per-coordinate initialization and equality scan are charged separately.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Physical.Owned Finset RoutingISA

variable {n d : ℕ}

/-- The allowance of a native packet candidate loop with the indicated callback. -/
def packetScan (n d blocks callback : ℕ) :=
  (∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then callback else 1))+1

private theorem scale_scan {N : ℕ} (a b : Fin N → ℕ) (K : ℕ) (hk : 1 ≤ K)
    (bound : ∀ t, a t ≤ K*b t) : (∑ t, a t)+1 ≤ K*((∑ t, b t)+1) := by
  rw [Nat.mul_add,Finset.mul_sum,Nat.mul_one]
  exact Nat.add_le_add (sum_le_sum fun t _ => bound t) hk

private theorem packetScan_le (n d blocks b h K s callback : ℕ) :
    packetScan n d blocks callback ≤ (callback+1)*packetTicks n d blocks b h K s := by
  apply scale_scan _ _ _ (Nat.le_add_left 1 callback)
  intro t
  split_ifs with hv
  · have pos : 1 ≤ 6*n+22+Scatter.ownedPacketCost n b h K s := by omega
    have le := Nat.mul_le_mul_left callback pos
    rw [Nat.mul_one] at le
    rw [Nat.add_mul callback 1, Nat.one_mul]
    omega
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private theorem singleTally_le (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :
    SingleTally.rowCost i u v (blocks*width) ≤ (13*(n+1)+8)*singleTicks blocks width i u v := by
  let k := 13*(n+1)+7
  change _ ≤ (k+1)*_
  apply scale_scan _ _ _ (Nat.le_add_left 1 k)
  intro t
  split_ifs with hv
  · let x := 6*n+20+(Scatter.startSingle.slots+5*(blocks*width)+2)
    have st : 3 ≤ Scatter.startSingle.slots := by decide
    have len : blocks*width ≤ x := by dsimp only [x]; omega
    have base : 6*n+20+5 ≤ x := by dsimp only [x]; omega
    have le := Nat.mul_le_mul_right k len
    rw [Nat.mul_comm x k] at le
    change 6*n+20+(5+blocks*width*k) ≤ (k+1)*x
    rw [Nat.add_mul k 1,Nat.one_mul]
    omega
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

/-- Actual local declaration tally. A strict tally has one packet and two ordered
singleton passes, with their initializations and intervening register swap. -/
def tallyTicks (blocks b h K : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  if u = v then 4+SingleTally.rowCost i u v (blocks*(h*b)) else
    packetScan n d blocks (PacketTally.cost n K h) + ((4+SingleTally.rowCost i u v (blocks*(h*b)))+
      (3+(4+SingleTally.rowCost i v u (blocks*(h*b)))))

/-- The numerical allowance agrees with the strict tally in either local role. -/
theorem tallyTicks_strict (blocks b h K : ℕ) (i : Fin (n+1)) (sym : Symbols d) :
    tallyTicks blocks b h K i sym.val.1 sym.val.2 = DeclaredRow.strictCost i sym blocks b K h ∧
    tallyTicks blocks b h K i sym.val.2 sym.val.1 = DeclaredRow.strictCost i sym blocks b K h := by
  constructor <;> simp only [tallyTicks,sym.property.ne,sym.property.ne',ite_false,DeclaredRow.strictCost,packetScan]
  all_goals omega

/-- The directory emitter runs only at strict rows and charges its true selector width. -/
def vertexTicks (n d blocks K h : ℕ) (u v : Fin d) :=
  if u = v then 0 else packetScan n d blocks (2+OwnedVertex.emitPacketCost n (Tally.selectorWidth n K h))

/-- Constant relating a packet or singleton declaration tally to its scatter trial. -/
def tallyFactor (n K h : ℕ) := max (PacketTally.cost n K h+1) (13*(n+1)+8)

/-- Fixed-format factor for the half-cube directory writer. -/
def vertexFactor (n K h : ℕ) := 2+OwnedVertex.emitPacketCost n (Tally.selectorWidth n K h)+1

private theorem tallyTicks_le (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) :
    tallyTicks blocks b h K i u v ≤ tallyFactor n K h*scatterRoleTicks blocks b h K s i u v+11 := by
  let C := tallyFactor n K h
  have hp := (packetScan_le n d blocks b h K s (PacketTally.cost n K h)).trans
    (Nat.mul_le_mul_right _ (show PacketTally.cost n K h+1 ≤ C from le_max_left ..))
  have single (x y : Fin d) := (singleTally_le blocks (h*b) i x y).trans
    (Nat.mul_le_mul_right _ (show 13*(n+1)+8 ≤ C from le_max_right ..))
  have huv := single u v
  have hvu := single v u
  by_cases diag : u = v
  · simp only [tallyTicks,scatterRoleTicks,diag,ite_true] at huv ⊢
    dsimp only [C] at huv
    omega
  · simp only [tallyTicks,scatterRoleTicks,diag,ite_false,Nat.mul_add]
    dsimp only [C] at hp huv hvu
    omega

private theorem vertexTicks_le (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) :
    vertexTicks n d blocks K h u v ≤ vertexFactor n K h*scatterRoleTicks blocks b h K s i u v := by
  by_cases diag : u = v
  · simp [vertexTicks,diag]
  · simp only [vertexTicks,scatterRoleTicks,diag,ite_false]
    exact (packetScan_le n d blocks b h K s _).trans (Nat.mul_le_mul_left _ (by omega))

/-- Cost of one local group role, including fixed setup and a clear and comparison
at each coordinate, followed by the three actual selected-row phases. -/
def nativeRoleTicks (blocks b h K s fixed each : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  fixed + (n+1)*each + scatterRoleTicks blocks b h K s i u v +
    tallyTicks blocks b h K i u v + vertexTicks n d blocks K h u v

/-- Combined coefficient for the three fixed-format phases. -/
def phaseFactor (n K h : ℕ) := 1+tallyFactor n K h+vertexFactor n K h

/-- Coefficient on candidate scans and per-coordinate initialization. -/
def nativeProbe (n K h fixed each : ℕ) := fixed+(n+1)*each+11+phaseFactor n K h*scatterProbe n

/-- Coefficient on physical raw wires. -/
def nativeBit (n b h K s : ℕ) := phaseFactor n K h*scatterBit n b h K s

/-- The full checked row has a fixed preparation budget and a charge for exactly its raw inventory. -/
theorem nativeRoleTicks_le_trials (blocks b h K s fixed each : ℕ) (i : Fin (n+1)) (u v : Fin d)
    (positive : 0 < h*b) :
    nativeRoleTicks blocks b h K s fixed each i u v ≤
      nativeProbe n K h fixed each*(d^n)^2 + nativeBit n b h K s*rowRaw blocks (h*b) i u v := by
  let Z := (d^n)^2
  have hz : 0 < Z := pow_pos (pow_pos (Nat.zero_lt_of_lt u.isLt) _) _
  have hs := scatterRoleTicks_le_trials blocks b h K s i u v positive
  have ht := tallyTicks_le blocks b h K s i u v
  have hv := vertexTicks_le blocks b h K s i u v
  let k := fixed+(n+1)*each+11
  calc
    _ ≤ k+phaseFactor n K h*scatterRoleTicks blocks b h K s i u v := by
      simp only [nativeRoleTicks,k,phaseFactor,Nat.add_mul,Nat.one_mul]
      omega
    _ ≤ k*Z+phaseFactor n K h*(scatterProbe n*Z+scatterBit n b h K s*rowRaw blocks (h*b) i u v) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ hz) (Nat.mul_le_mul_left _ hs)
    _ = _ := by dsimp only [nativeProbe,nativeBit,k,Z]; ring

/-- A full-label squared allowance also bounds each checked role. -/
theorem nativeRoleTicks_le (blocks b h K s fixed each : ℕ) (i : Fin (n+1)) (u v : Fin d)
    (positive : 0 < h*b) :
    nativeRoleTicks blocks b h K s fixed each i u v ≤
      nativeProbe n K h fixed each*(d^(n+1))^2 + nativeBit n b h K s*rowRaw blocks (h*b) i u v := by
  have hd : d^n ≤ d^(n+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt u.isLt)
  exact (nativeRoleTicks_le_trials blocks b h K s fixed each i u v positive).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)) _)

/-- The numeric quotient and remainder in the native outer counter are exactly
the two coordinates of the finite product used to charge the ordered roles. -/
theorem linear_teamClock (d : ℕ) (owner cost : ℕ → ℕ) (team overhead : ℕ) :
    (∑ q ∈ range (d*d), (overhead + if owner (q/d) = team then cost q else 0)) =
      teamClock (fun u : Fin d => owner u.val) team overhead (fun u v => cost (finProdFinEquiv (u,v)).val) := by
  let f (p : Fin d × Fin d) := overhead + if owner p.1.val = team then cost (finProdFinEquiv p).val else 0
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ p, f p := Fintype.sum_equiv finProdFinEquiv.symm _ f fun q => by
      dsimp only [f]; rw [Equiv.apply_symm_apply]; rfl
    _ = _ := Fintype.sum_prod_type f

/-- Clock for the native linear dispatcher with its actual setup, classifications,
advances and final guard, using the weight cap of the team chosen by the schedule. -/
theorem nativeTeamTicks_le {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d = l.groups)
    (ht : dispatch.teamID = team.val) (X s fixed each : ℕ) (cost : ℕ → ℕ) (positive : 0 < h*b)
    (role : ∀ u v : Fin l.groups, cost (finProdFinEquiv (u,v)).val ≤
      nativeRoleTicks blocks b h K s fixed each D.1 u v)
    (cap : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    TeamRows.ticks dispatch (fun u => mem (teams.owners+u)) cost ≤
      TeamRowPrepare.setup.slots + ((TeamRowPrepare.prepare.slots+5+nativeProbe n K h fixed each)*
      (l.groups^(n+1))^4 + nativeBit n b h K s*(1000000*X/256)) + 1 := by
  rw [TeamRows.ticks,hd,ht,linear_teamClock l.groups (fun u => mem (teams.owners+u)) cost team.val
    (TeamRowPrepare.prepare.slots+5)]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  exact teamClock_le_exterior result image team X _ _ _ _ (fun u v =>
    (role u v).trans (nativeRoleTicks_le blocks b h K s fixed each D.1 u v positive)) cap

/-- Read a physical role allowance at the corresponding linear counter position. -/
def roleAt {d : ℕ} (role : Fin d → Fin d → ℕ) (q : ℕ) :=
  if hq : q < d*d then
    let p := finProdFinEquiv.symm (⟨q,hq⟩ : Fin (d*d))
    role p.1 p.2
  else 0

/-- The actual ordered row key retrieves its role in either orientation. -/
theorem roleAt_pair {d : ℕ} (role : Fin d → Fin d → ℕ) (u v : Fin d) :
    roleAt role (finProdFinEquiv (u,v)).val = role u v := by
  simp only [roleAt,dite_eq_left (finProdFinEquiv (u,v)).isLt,Fin.eta,Equiv.symm_apply_apply]

/-- At the actual role allowance, the only length-dependent terms in the team clock
are the fourth power of the number of labels and the scaled team cap. -/
theorem nativeTeamTicks_at_roles {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d = l.groups)
    (ht : dispatch.teamID = team.val) (X s fixed each : ℕ) (positive : 0 < h*b)
    (cap : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    TeamRows.ticks dispatch (fun u => mem (teams.owners+u))
      (roleAt (nativeRoleTicks blocks b h K s fixed each D.1 : Fin l.groups → Fin l.groups → ℕ)) ≤
      TeamRowPrepare.setup.slots + ((TeamRowPrepare.prepare.slots+5+nativeProbe n K h fixed each)*
      (l.groups^(n+1))^4 + nativeBit n b h K s*(1000000*X/256)) + 1 :=
  nativeTeamTicks_le result image team dispatch hd ht X s fixed each _ positive
    (fun u v => (roleAt_pair _ u v).le) cap

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI
end
