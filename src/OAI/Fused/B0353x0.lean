-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0297x0
import OAI.Fused.B0336
import OAI.Fused.B0310
import OAI.Fused.B0280x0

-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingBanks
section
/-! # Readback of packet vertices and singleton endpoints across mixed scatter rows

A physical view records either one singleton word or all lookup inputs of a packet
vertex. The ordered symbol pair identifies the team-row iteration that supplies it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned Physical.VertexIndex HostAddress Scatter RoutingISA
open VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally
open RoutingISA.OwnedVertex (bankAt)

variable {n d blocks b h K s w : ℕ}

/-- Global assignment, packet bank and singleton reservation as seen by this team. -/
structure Data (n d blocks b h K s : ℕ) where
  /-- Chosen grouping coordinate. -/
  axis : Fin (n+1)
  /-- Absolute packet-bank base. -/
  packetBase : ℕ
  /-- Absolute singleton-bank base. -/
  singleBase : ℕ
  /-- Selector of each globally indexed packet. -/
  select : Packet n d blocks → Selector n K h
  /-- Packet demand words in the physical assignment. -/
  demand : Packet n d blocks → Ends n → Fin (h*b) → Bool
  /-- Packet supply words in the physical assignment. -/
  supply : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool
  /-- Singleton words indexed by their actual label pair and ordinal. -/
  value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool

/-- A physical local input that must survive the whole native team traversal. -/
inductive View (n d blocks width : ℕ)
  | single (q : SingleSlot n d blocks width) (side : Bool)
  | vertex (p : Packet n d blocks) (v : Vertex (n+1))

variable (A : Data n d blocks b h K s)

/-- Address of a real singleton slot in the linear product-label-pair bank. -/
def Data.singleAddr (q : SingleSlot n d blocks (h*b)) :=
  A.singleBase+(code q.1.val.1*d^(n+1)+code q.1.val.2)*(blocks*(h*b))+q.2.val

/-- Address of the packet bank used by this team's vertex lookups. -/
def Data.packetAddr (p : Packet n d blocks) := bankAt A.packetBase (bankWidth n b h K s) p

/-- Native words read by a correct local view. -/
def Data.Holds (m : Memory w) : View n d blocks (h*b) → Prop
  | .single q _ => m (A.singleAddr q) = wordBit w (A.value q.1.val q.2)
  | .vertex p v => VertexAt m (A.packetAddr p) (A.select p) v (A.demand p) (A.supply p)

/-- Ordered symbol row, starting with the owned endpoint's group. -/
def View.row (axis : Fin (n+1)) : View n d blocks (h*b) → Fin d × Fin d
  | .single q side =>
    if side then (q.1.val.2 axis,q.1.val.1 axis) else (q.1.val.1 axis,q.1.val.2 axis)
  | .vertex p v =>
    if cornerBits p v axis then ((p.1.1 axis).val.2,(p.1.1 axis).val.1)
    else ((p.1.1 axis).val.1,(p.1.1 axis).val.2)

/-- The first symbol of the visiting packet row is precisely its endpoint's physical owner symbol. -/
theorem View.vertex_row_owner (axis : Fin (n+1)) (p : Packet n d blocks) (v : Vertex (n+1)) :
    ((View.vertex p v : View n d blocks (h*b)).row axis).1 = vertexLabel p v axis := by
  by_cases c : cornerBits p v axis <;> simp [View.row,vertexLabel,c]

/-- The actual per-row scatter data before a packet stage. -/
def Data.packet (pair : Symbols d) (high : Bool) (sel cross : ℕ) : PacketRowData n d blocks b h K s :=
  ⟨A.axis,pair,high,A.packetBase,bankWidth n b h K s,sel,cross,A.select,A.demand,A.supply⟩

/-- The actual singleton row data used on the diagonal or after the packet stage. -/
def Data.single (left right : Fin d) (sel cross : ℕ) : SingleRowData n d (blocks*(h*b)) :=
  ⟨A.axis,left,right,A.singleBase,sel,cross,A.value⟩

/-- The two physical reservations are disjoint on the addressed packet rectangles. -/
def Data.Separate : Prop := ∀ p : Packet n d blocks,
  A.packetAddr p+bankWidth n b h K s ≤ A.singleBase ∨
    A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ A.packetAddr p

/-- Transport a vertex's entire native lookup across agreement on its packet bank. -/
theorem Data.vertex_congr {m m' : Memory w} (p : Packet n d blocks) (v : Vertex (n+1))
    (eq : ∀ j : Fin (bankWidth n b h K s), m' (A.packetAddr p+j.val) = m (A.packetAddr p+j.val))
    (old : A.Holds m (.vertex p v)) : A.Holds m' (.vertex p v) := by
  constructor
  · intro j
    have bound : j.val < bankWidth n b h K s := by unfold bankWidth supplyBase; have := j.isLt; omega
    exact (congrArg Fin.val (eq ⟨_,bound⟩)).trans (old.selector j)
  · intro e hit j
    have range := (demandOffset_range (K := K) e j).2
    have bound : demandOffset n b h K e j < bankWidth n b h K s := by unfold bankWidth; omega
    exact (congrArg Fin.val (eq ⟨_,bound⟩)).trans (old.demand e hit j)
  · intro e hit j
    exact (congrArg Fin.val (eq ⟨_,(supplyOffset_range (b := b) (A.select p) e j).2⟩)).trans (old.supply e hit j)

/-- A singleton stage preserves all previously correct physical views, including those
in the disjoint packet reservation and those revisited from another owned endpoint. -/
theorem Data.single_keeps (sep : A.Separate) (left right : Fin d) (sel cross : ℕ)
    (m : Memory w) (x : View n d blocks (h*b)) (old : A.Holds m x) :
    A.Holds (((A.single left right sel cross).before m (singlePairTrials n d)).2) x := by
  let D := A.single left right sel cross
  cases x with
  | single q side => exact D.final_preserves_correct m q.1.val q.2 old
  | vertex p v =>
    apply A.vertex_congr p v _ old
    intro j
    apply D.final_outside
    have hj := j.isLt
    change _ < A.singleBase ∨ A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ _
    rcases sep p with small | large <;> omega

private theorem singleAddr_range (q : SingleSlot n d blocks (h*b)) :
    A.singleBase ≤ A.singleAddr q ∧ A.singleAddr q < A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) := by
  let k := code q.1.val.1*d^(n+1)+code q.1.val.2
  have lt : k < d^(n+1)*d^(n+1) := by
    have he := (finProdFinEquiv (finFunctionFinEquiv q.1.val.1,finFunctionFinEquiv q.1.val.2)).isLt
    change code q.1.val.2 + d^(n+1)*code q.1.val.1 < _ at he
    simpa only [k,Nat.mul_comm,Nat.add_comm] using he
  have lim := Nat.mul_le_mul_right (blocks*(h*b)) lt
  rw [Nat.succ_mul] at lim
  have hj := q.2.isLt
  change A.singleBase ≤ A.singleBase+k*(blocks*(h*b))+q.2.val ∧ _
  change _ ∧ A.singleBase+k*(blocks*(h*b))+q.2.val < _
  omega

/-- A packet stage preserves every previously correct singleton and every previously
correct vertex, even if the two opposing symbol groups are assigned to the same team. -/
theorem Data.packet_keeps (sep : A.Separate) (hw : 0 < w) (pair : Symbols d) (high : Bool)
    (sel cross : ℕ) (m : Memory w) (x : View n d blocks (h*b)) (old : A.Holds m x) :
    A.Holds (((A.packet pair high sel cross).before m (packetTrials n d blocks)).mem) x := by
  let D := A.packet pair high sel cross
  cases x with
  | vertex p v => exact D.before_preserves_vertexAt p v m hw le_rfl old _ le_rfl
  | single q side =>
    apply D.before_invariant m (fun u => u (A.singleAddr q) = wordBit w (A.value q.1.val q.2)) old _ _ le_rfl
    intro p _ z hold
    rw [D.visit_outside p z _ ?_]
    · exact hold
    have bounds := singleAddr_range A q
    change A.singleAddr q < A.packetAddr p ∨ A.packetAddr p+bankWidth n b h K s ≤ A.singleAddr q
    rcases sep p with small | large <;> omega

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingBanksRow
section
/-! # Concrete three-pass and diagonal updates of the physical view banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned Physical.VertexIndex Scatter RoutingISA VPVNP.BurstRAM Tally

variable {n d blocks b h K s w : ℕ} (A : Data n d blocks b h K s)

/-- The packet scatter, then the two singleton orientations, using each preceding
stage's actual returned selector and crossing cursors and its complete memory. -/
def Data.strictMem (pair : Symbols d) (high : Bool) (sel cross : ℕ) (m : Memory w) : Memory w :=
  let D := A.packet pair high sel cross
  let endP := D.before m (packetTrials n d blocks)
  let first := A.single pair.val.1 pair.val.2 endP.sel endP.cross
  let endA := first.before endP.mem (singlePairTrials n d)
  let second := A.single pair.val.2 pair.val.1 endP.sel endA.1
  (second.before endA.2 (singlePairTrials n d)).2

/-- Scatter update at one actual ordered endpoint view; the diagonal has only one
singleton family, and the lower and upper rows visit the two sides of each packet. -/
def Data.rowMem (left right : Fin d) (sel cross : ℕ) (m : Memory w) : Memory w :=
  if lt : left < right then A.strictMem ⟨(left,right),lt⟩ false sel cross m
  else if gt : right < left then A.strictMem ⟨(right,left),gt⟩ true sel cross m
  else ((A.single left right sel cross).before m (singlePairTrials n d)).2

/-- All three stages of a strict endpoint view retain every previously correct local input. -/
theorem Data.strict_keeps (sep : A.Separate) (hw : 0 < w) (pair : Symbols d) (high : Bool)
    (sel cross : ℕ) (m : Memory w) (x : View n d blocks (h*b)) (old : A.Holds m x) :
    A.Holds (A.strictMem pair high sel cross m) x :=
  A.single_keeps sep _ _ _ _ _ x (A.single_keeps sep _ _ _ _ _ x (A.packet_keeps sep hw pair high sel cross m x old))

/-- The memory returned by either kind of native row retains all earlier reads. -/
theorem Data.row_keeps (sep : A.Separate) (hw : 0 < w) (left right : Fin d) (sel cross : ℕ)
    (m : Memory w) (x : View n d blocks (h*b)) (old : A.Holds m x) :
    A.Holds (A.rowMem left right sel cross m) x := by
  unfold Data.rowMem
  split
  · exact A.strict_keeps sep hw _ _ _ _ _ _ old
  split
  · exact A.strict_keeps sep hw _ _ _ _ _ _ old
  · exact A.single_keeps sep _ _ _ _ _ _ old

private theorem strict_single (sep : A.Separate) (pair : Symbols d) (high : Bool) (sel cross : ℕ)
    (m : Memory w) (q : SingleSlot n d blocks (h*b)) (side : Bool)
    (hit : (q.1.val.1 A.axis = pair.val.1 ∧ q.1.val.2 A.axis = pair.val.2) ∨
      (q.1.val.1 A.axis = pair.val.2 ∧ q.1.val.2 A.axis = pair.val.1)) :
    A.Holds (A.strictMem pair high sel cross m) (.single q side) := by
  let endP := (A.packet pair high sel cross).before m (packetTrials n d blocks)
  let first := A.single pair.val.1 pair.val.2 endP.sel endP.cross
  let endA := first.before endP.mem (singlePairTrials n d)
  let second := A.single pair.val.2 pair.val.1 endP.sel endA.1
  rcases hit with ab | ba
  · apply A.single_keeps sep pair.val.2 pair.val.1 endP.sel endA.1 endA.2 (.single q side)
    exact first.final_slot endP.mem q ab.1 ab.2
  · exact second.final_slot endA.2 q ba.1 ba.2

private theorem strict_vertex (sep : A.Separate) (hw : 0 < w) (pair : Symbols d) (high : Bool) (sel cross : ℕ)
    (m : Memory w) (p : Packet n d blocks) (v : Vertex (n+1))
    (inRow : p.1.1 A.axis = pair) (own : vertexLabel p v A.axis = groupSymbol p A.axis high) :
    A.Holds (A.strictMem pair high sel cross m) (.vertex p v) := by
  let D := A.packet pair high sel cross
  exact A.single_keeps sep _ _ _ _ _ _ (A.single_keeps sep _ _ _ _ _ _
    (D.final_vertexAt m hw le_rfl p inRow v own))

/-- A complete native iteration supplies every physical view designated by its ordered
row, even when the two ends of a singleton share the chosen coordinate symbol. -/
theorem Data.row_hits (sep : A.Separate) (hw : 0 < w) (sel cross : ℕ) (m : Memory w)
    (x : View n d blocks (h*b)) : A.Holds (A.rowMem (x.row A.axis).1 (x.row A.axis).2 sel cross m) x := by
  cases x with
  | single q side =>
    let u := q.1.val.1 A.axis
    let v := q.1.val.2 A.axis
    rcases lt_trichotomy u v with lt | eq | gt
    · cases side
      · change A.Holds (A.rowMem u v _ _ _) _
        rw [Data.rowMem,dite_eq_left lt]
        exact strict_single A sep _ _ _ _ _ _ _ (Or.inl ⟨rfl,rfl⟩)
      · change A.Holds (A.rowMem v u _ _ _) _
        rw [Data.rowMem,dite_eq_right lt.not_gt,dite_eq_left lt]
        exact strict_single A sep _ _ _ _ _ _ _ (Or.inl ⟨rfl,rfl⟩)
    · have same (sd : Bool) : A.Holds (A.rowMem u u sel cross m) (.single q sd) := by
        rw [Data.rowMem,dite_eq_right (lt_irrefl _),dite_eq_right (lt_irrefl _)]
        exact (A.single u u sel cross).final_slot m q rfl eq.symm
      cases side
      · change A.Holds (A.rowMem u v _ _ _) _
        rw [← eq]; exact same _
      · change A.Holds (A.rowMem v u _ _ _) _
        rw [← eq]; exact same _
    · cases side
      · change A.Holds (A.rowMem u v _ _ _) _
        rw [Data.rowMem,dite_eq_right gt.not_gt,dite_eq_left gt]
        exact strict_single A sep _ _ _ _ _ _ _ (Or.inr ⟨rfl,rfl⟩)
      · change A.Holds (A.rowMem v u _ _ _) _
        rw [Data.rowMem,dite_eq_left gt]
        exact strict_single A sep _ _ _ _ _ _ _ (Or.inr ⟨rfl,rfl⟩)
  | vertex p v =>
    have lt : (p.1.1 A.axis).val.1 < (p.1.1 A.axis).val.2 := (p.1.1 A.axis).property
    cases bit : cornerBits p v A.axis
    · change A.Holds (A.rowMem (((View.vertex p v : View n d blocks (h*b)).row A.axis).1) _ _ _ _) _
      simp only [View.row,bit,Bool.false_eq_true,ite_false,Data.rowMem,dite_eq_left lt]
      apply strict_vertex A sep hw _ _ _ _ _ _ _ rfl
      simp [vertexLabel,bit,groupSymbol]
    · simp only [View.row,bit,ite_true,Data.rowMem,dite_eq_right lt.not_gt,dite_eq_left lt]
      apply strict_vertex A sep hw _ _ _ _ _ _ _ rfl
      simp [vertexLabel,bit,groupSymbol]

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingBanksFrame
section
/-! # Preserving scattered words through the vertex directory and row tally -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned HostAddress RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {n d blocks b h K s w : ℕ} (A : Data n d blocks b h K s)

/-- Actual words needed by the team's scattered singleton and packet banks. -/
def Data.BankWord (a : ℕ) : Prop :=
  (∃ q : SingleSlot n d blocks (h*b), a = A.singleAddr q) ∨
    ∃ p : Packet n d blocks, ∃ j : Fin (bankWidth n b h K s), a = A.packetAddr p+j.val

/-- A subsequent native memory update with the same reserved words preserves every local view. -/
theorem Data.holds_of_words {m m' : Memory w} (eq : ∀ a, A.BankWord a → m' a = m a)
    (x : View n d blocks (h*b)) (old : A.Holds m x) : A.Holds m' x := by
  cases x with
  | single q side => exact (eq _ (Or.inl ⟨q,rfl⟩)).trans old
  | vertex p v => exact A.vertex_congr p v (fun j => eq _ (Or.inr ⟨p,j,rfl⟩)) old

/-- The actual append-only vertex directory preserves every bank word below its start,
and the subsequent native row tally preserves every bank word outside its scratch and totals. -/
theorem Data.post_row_words {scatter final : Memory w} (pair : Symbols d) (high : Bool) (out base scratch : ℕ)
    (below : ∀ a, A.BankWord a → a < out)
    (away : ∀ a, A.BankWord a → PacketTally.Outside n h base scratch a)
    (tally : ∀ a, PacketTally.Outside n h base scratch a →
      readings final a = (OwnedVertex.rowImage (blocks := blocks) A.axis pair high A.packetBase
        (bankWidth n b h K s) (selectorWidth n K h) out (readings scatter) (packetTrials n d blocks)).2 a) :
    ∀ a, A.BankWord a → final a = scatter a := by
  intro a word
  apply Fin.ext
  exact (tally a (away a word)).trans
    ((OwnedVertex.rowImage_frame (blocks := blocks) A.axis pair high A.packetBase (bankWidth n b h K s)
      (selectorWidth n K h) out (readings scatter) (packetTrials n d blocks)).2 a (below a word))

/-- One physical assignment with the native reservations of its current team. -/
def Data.atTeam {Team : Type*} (pack singles : Team → ℕ) (t : Team) : Data n d blocks b h K s :=
  {A with packetBase := pack t, singleBase := singles t}

/-- Extract the two kinds of actual endpoint words from completed owned packet and
singleton views, in the address convention of the padded host. -/
theorem Data.endBanks_of_views {Team : Type*} (hw : 0 < w) (group : Fin d → Team)
    (pack singles : Team → ℕ) (mem : Team → Memory w)
    (views : ∀ t (x : View n d blocks (h*b)), group (x.row A.axis).1 = t →
      (A.atTeam pack singles t).Holds (mem t) x) :
    EndBanks A.axis group pack singles (fun t => readings (mem t))
      (fun q => A.value q.1.val q.2) A.demand K s := by
  constructor
  · intro q side t
    have own : group (((View.single q side).row A.axis).1) = t := by
      cases side <;> rfl
    have ok := views t (.single q side) own
    change mem t ((A.atTeam pack singles t).singleAddr q) = wordBit w (A.value q.1.val q.2) at ok
    exact (congrArg Fin.val ok).trans (Nat.mod_eq_of_lt
      ((A.value q.1.val q.2).toNat_le.trans_lt (one_lt_pow₀ (by decide) hw.ne')))
  · intro p v side j t
    let vertex := if side then stop v else start v
    have own := congrArg group (View.vertex_row_owner (b := b) (h := h) A.axis p vertex)
    have read := views t (.vertex p vertex) own
    exact read.demand (v,side) rfl j

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingBanksFold
section
/-! # Owned bank readback at the end of the complete native team-row traversal

For each physical view, the ordered-pair counter reaches its designated row once.
All later rows preserve the completed view, including another side of the same packet.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical HostAddress TeamRows VPVNP.BurstRAM RoutingISA Tally

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}
  (A : Data n l.d blocks b h K s)

/-- Once the ordered-pair cursor has passed an owned view's row, its actual local
input is present. The per-row premise concerns only the genuine scatter's memory
image on its reserved addresses, permitting the vertex directory and tally writes. -/
theorem Data.fold_holds (owner : Fin l.d → ℕ) (step : Fin l.d → Fin l.d → ViewState w → ViewState w)
    (start : ViewState w) (sel cross : Fin l.d → Fin l.d → ℕ) (sep : A.Separate) (hw : 0 < w)
    (row : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let z := fold l owner step start q.val
      owner p.1 = l.teamID → ∀ a, A.BankWord a →
        (step p.1 p.2 z).mem a = A.rowMem p.1 p.2 (sel p.1 p.2) (cross p.1 p.2) z.mem a)
    (x : View n l.d blocks (h*b)) (owned : owner (x.row A.axis).1 = l.teamID)
    (k : ℕ) (past : (finProdFinEquiv (x.row A.axis)).val < k) (hk : k ≤ l.d*l.d) :
    A.Holds (fold l owner step start k).mem x := by
  let q := finProdFinEquiv (x.row A.axis)
  change q.val < k at past
  induction k with
  | zero => omega
  | succ k ih =>
    let pos : Fin (l.d*l.d) := ⟨k,hk⟩
    let p := finProdFinEquiv.symm pos
    have unfoldRow : fold l owner step start (k+1) =
        if owner p.1 = l.teamID then step p.1 p.2 (fold l owner step start k) else fold l owner step start k := by
      exact fold_succ l owner step start k hk
    rw [unfoldRow]
    by_cases here : q.val = k
    · have same : p = x.row A.axis := by
        have eq : pos = q := Fin.ext here.symm
        rw [show p = finProdFinEquiv.symm pos from rfl,eq,show q = finProdFinEquiv (x.row A.axis) from rfl,
          Equiv.symm_apply_apply]
      rw [same,ite_eq_left owned]
      have matchRow := row pos (by change owner p.1 = l.teamID; rw [same]; exact owned)
      change ∀ a, A.BankWord a → (step p.1 p.2 (fold l owner step start k)).mem a =
        A.rowMem p.1 p.2 (sel p.1 p.2) (cross p.1 p.2) (fold l owner step start k).mem a at matchRow
      rw [same] at matchRow
      exact A.holds_of_words matchRow x (A.row_hits sep hw _ _ _ x)
    · have old := ih (by omega) (by omega)
      by_cases visit : owner p.1 = l.teamID
      · rw [ite_eq_left visit]
        exact A.holds_of_words (row pos visit) x (A.row_keeps sep hw p.1 p.2 _ _ _ x old)
      · rw [ite_eq_right visit]
        exact old

/-- The final memories of the native team folds supply both actual endpoint banks of
the padded host, uniformly across singleton bits and packet demand words. -/
theorem Data.fold_endBanks {Team : Type*} (group : Fin l.d → Team) (number : Team → ℕ)
    (pack singles : Team → ℕ) (step : Team → Fin l.d → Fin l.d → ViewState w → ViewState w)
    (start : Team → ViewState w) (sel cross : Team → Fin l.d → Fin l.d → ℕ) (hw : 0 < w)
    (sep : ∀ t, (A.atTeam pack singles t).Separate)
    (row : ∀ t (q : Fin (l.d*l.d)), let p := pairAt l.d q
      let z := fold {l with teamID := number t} (number ∘ group) (step t) (start t) q.val
      number (group p.1) = number t → ∀ a, (A.atTeam pack singles t).BankWord a →
        (step t p.1 p.2 z).mem a = (A.atTeam pack singles t).rowMem p.1 p.2 (sel t p.1 p.2) (cross t p.1 p.2) z.mem a) :
    EndBanks A.axis group pack singles
      (fun t => readings (fold {l with teamID := number t} (number ∘ group) (step t) (start t) (l.d*l.d)).mem)
      (fun q => A.value q.1.val q.2) A.demand K s := by
  apply A.endBanks_of_views hw
  intro t x owned
  exact (A.atTeam pack singles t).fold_holds (l := {l with teamID := number t}) (number ∘ group) (step t)
    (start t) (sel t) (cross t) (sep t) hw (row t) x (congrArg number owned) _ (finProdFinEquiv (x.row A.axis)).isLt le_rfl

/-- Fold the concrete strict and diagonal store images themselves. Each returned team
memory has all the physical singleton and packet endpoint words, independently of its
initial memory and the native source cursor positions. -/
theorem Data.scatter_endBanks {Team : Type*} (group : Fin l.d → Team) (number : Team → ℕ)
    (pack singles : Team → ℕ) (start : Team → ViewState w) (sel cross : Team → Fin l.d → Fin l.d → ℕ)
    (hw : 0 < w) (sep : ∀ t, (A.atTeam pack singles t).Separate) :
    let step t g f (z : ViewState w) := {z with mem := (A.atTeam pack singles t).rowMem g f (sel t g f) (cross t g f) z.mem}
    EndBanks A.axis group pack singles
      (fun t => readings (fold {l with teamID := number t} (number ∘ group) (step t) (start t) (l.d*l.d)).mem)
      (fun q => A.value q.1.val q.2) A.demand K s := by
  intro step
  exact A.fold_endBanks (l := l) group number pack singles step start sel cross hw sep (fun _ _ _ _ _ => rfl)

/-- The native ordered-row program has a complete positive trace, with its prescribed
private choices, whose output memory contains every owned physical input. The inventory,
role runs and row-word equality are needed only at the genuine reached prefix states. -/
theorem Data.scan_views (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (strict diagonal : Code) (owner : Fin l.d → ℕ) (cost : ℕ → ℕ) (bits : ℕ → List Bool)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (r : Bank w) (m : Memory w)
    (fit : l.Fits w) (hf : readings pub 0 = l.frame)
    (inventory : ∀ q, let z := fold l owner step ⟨readings r 7,m⟩ q
      l.Fields (readings z.mem) ∧ ∀ g : Fin l.d, readings z.mem (l.ownerBase+g.val) = owner g)
    (role : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let z := fold l owner step ⟨readings r 7,m⟩ q.val
      let next := step p.1 p.2 z
      owner p.1 = l.teamID → ∀ u : Bank w, readings u 7 = z.out →
        TeamRowPrepare.ReadyRow l (readings z.mem) q.val (.ofWords u z.mem) →
        Owned.TraceRun pub mac (if p.1 = p.2 then diagonal else strict) u z.mem (bits q.val) (cost q.val)
          (fun t mt => readings t 7 = next.out ∧ mt = next.mem ∧ readings t 22 = q.val ∧ readings t 23 = l.d*l.d))
    (sel cross : Fin l.d → Fin l.d → ℕ) (sep : A.Separate) (hw : 0 < w)
    (row : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let z := fold l owner step ⟨readings r 7,m⟩ q.val
      owner p.1 = l.teamID → ∀ a, A.BankWord a →
        (step p.1 p.2 z).mem a = A.rowMem p.1 p.2 (sel p.1 p.2) (cross p.1 p.2) z.mem a) :
    Owned.TraceRun pub mac (scan strict diagonal) r m (choices l (wordOwner owner) bits)
      (ticks l (wordOwner owner) cost) (fun _ mt => ∀ x : View n l.d blocks (h*b),
        owner (x.row A.axis).1 = l.teamID → A.Holds mt x) := by
  apply (scan_fold pub mac strict diagonal l owner cost bits step r m fit hf inventory role).mono le_rfl
  intro _ _ post x own
  rw [post.2.1]
  exact A.fold_holds owner step _ sel cross sep hw row x own _ (finProdFinEquiv (x.row A.axis)).isLt le_rfl

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingBanksOutside
section
/-! # Survival of the literal frame and metadata outside both scatter banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Scatter Physical Physical.Owned TeamRows RoutingISA VPVNP.BurstRAM Tally

variable {n d blocks b h K s w : ℕ} (A : Data n d blocks b h K s)

/-- A metadata address outside the complete singleton allocation and every packet bank. -/
def Data.Outside (a : ℕ) : Prop :=
  (a < A.singleBase ∨ A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ a) ∧
    ∀ p : Packet n d blocks, a < A.packetAddr p ∨ A.packetAddr p+bankWidth n b h K s ≤ a

/-- The actual stores of a strict or diagonal row preserve any original metadata word
outside both reservations. This covers the group owners, width and packet tables. -/
theorem Data.row_outside (g f : Fin d) (sel cross : ℕ) (m : Memory w) (a : ℕ) (away : A.Outside a) :
    A.rowMem g f sel cross m a = m a := by
  have single (u v : Fin d) (sc cc : ℕ) (input : Memory w) :
      ((A.single u v sc cc).before input (singlePairTrials n d)).2 a = input a :=
    (A.single u v sc cc).final_outside _ _ _ away.1
  have strict (pair : Symbols d) (high : Bool) : A.strictMem pair high sel cross m a = m a := by
    let D := A.packet pair high sel cross
    have packet := D.before_invariant m (fun z => z a = m a) rfl (fun p _ state hold =>
      (D.visit_outside p state a (away.2 p)).trans hold) (packetTrials n d blocks) le_rfl
    exact (single _ _ _ _ _).trans ((single _ _ _ _ _).trans packet)
  unfold Data.rowMem
  split
  · apply strict
  split
  · apply strict
  · apply single

/-- In the chronological team fold, each preserved metadata word equals its input value,
including on every skipped row and before the first owned row. -/
theorem Data.fold_outside {l : TeamRowPrepare.Layout} (A : Data n l.d blocks b h K s)
    (owner : Fin l.d → ℕ) (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w)
    (sel cross : Fin l.d → Fin l.d → ℕ) (a : ℕ) (away : A.Outside a) (keep : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let z := fold l owner step start q.val
      owner p.1 = l.teamID → (step p.1 p.2 z).mem a = A.rowMem p.1 p.2 (sel p.1 p.2) (cross p.1 p.2) z.mem a) (k : ℕ) (hk : k ≤ l.d*l.d) :
    (fold l owner step start k).mem a = start.mem a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have old := ih (by omega)
    rw [fold_succ _ _ _ _ k hk]
    by_cases active : owner (pairAt l.d ⟨k,hk⟩).1 = l.teamID
    · rw [ite_eq_left active]; exact (keep ⟨k,hk⟩ active).trans ((A.row_outside _ _ _ _ _ _ away).trans old)
    · simpa only [ite_eq_right active] using old

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI
end
