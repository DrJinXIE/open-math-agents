-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0322x3
import OAI.Fused.B0298x0
import OAI.Fused.B0310
import OAI.Fused.B0322x2
import OAI.Fused.B0268x0
import OAI.Fused.B0299x6
import OAI.Fused.B0320x2
import OAI.Fused.B0297x0
import OAI.Fused.B0309x2
import OAI.Fused.B0254
import OAI.Fused.B0323x1
import OAI.Fused.B0211

-- SOURCE OAI.Computability.BorderVNP.CubeScatterPacketReadback
section
/-! # Reading owned vertex words after the chronological packet-row scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned Physical.VertexIndex VPVNP.BurstRAM Tally
open RoutingISA.OwnedVertex (bankAt)
open private vertex_iff from OAI.Fused.B0211

namespace PacketRowData

variable {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s)

/-- A visited packet changes memory only inside its own complete bank. -/
theorem visit_outside (p : Packet n d blocks) (z : State w) (a : ℕ)
    (away : a < bankAt D.base D.stride p ∨ bankAt D.base D.stride p + bankWidth n b h K s ≤ a) :
    (D.visit p z).mem a = z.mem a := by
  let base := bankAt D.base D.stride p
  have pre : (selectorPositions (D.select p)).length = selectorWidth n K h := List.length_ofFn
  have len : (D.body p).length = bodyWidth n b h s := List.length_ofFn
  have span : selectorWidth n K h+bodyWidth n b h s = bankWidth n b h K s := by
    simp [bodyWidth,bankWidth,supplyBase,Nat.add_assoc]
  change a < base ∨ base+bankWidth n b h K s ≤ a at away
  change image _ (base+selectorWidth n K h) (image _ base z.mem) a = _
  rw [image_outside _ _ _ (by rw [len]; omega)]
  exact image_outside _ _ _ (by rw [pre]; omega)

/-- A lane in a different packet bank survives the entire update. -/
theorem visit_other_bank (p q : Packet n d blocks) (ne : p ≠ q) (z : State w)
    (stride : bankWidth n b h K s ≤ D.stride) (j : Fin (bankWidth n b h K s)) :
    (D.visit q z).mem (bankAt D.base D.stride p+j.val) = z.mem (bankAt D.base D.stride p+j.val) := by
  apply D.visit_outside
  have different : packetIndex p ≠ packetIndex q := fun eq => ne (packetIndex_injective eq)
  rcases lt_or_gt_of_ne different with less | more
  · have st := Nat.mul_le_mul_right D.stride (Nat.succ_le_of_lt less)
    rw [Nat.succ_mul] at st
    exact Or.inl (by unfold bankAt; have := j.isLt; omega)
  · have st := Nat.mul_le_mul_right D.stride (Nat.succ_le_of_lt more)
    rw [Nat.succ_mul] at st
    exact Or.inr (by unfold bankAt; omega)

/-- A predicate preserved by every selected update holds after every prefix of the row. -/
theorem before_invariant (m : Memory w) (P : Memory w → Prop) (initial : P m)
    (keep : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ z : State w,
      P z.mem → P (D.visit p z).mem) (k : ℕ) (hk : k ≤ packetTrials n d blocks) :
    P (D.before m k).mem := by
  induction k with
  | zero => exact initial
  | succ k ih =>
    let t : Fin (packetTrials n d blocks) := ⟨k,hk⟩
    by_cases ok : packetTrialValid t
    · rw [D.before_visit m t ok]
      exact keep _ (packetRowEquiv D.axis D.pair ⟨t,ok⟩).property _ (ih (by omega))
    · rw [D.before_skip m t ok]
      exact ih (by omega)

/-- The bank of a selected packet at the end of its row equals its own chronological update. -/
theorem final_word (m : Memory w) (stride : bankWidth n b h K s ≤ D.stride)
    (p : Packet n d blocks) (row : p.1.1 D.axis = D.pair) (j : Fin (bankWidth n b h K s)) :
    let t := (packetRowEquiv D.axis D.pair).symm ⟨p,row⟩
    let a := bankAt D.base D.stride p+j.val
    (D.before m (packetTrials n d blocks)).mem a = (D.visit p (D.before m t.val.val)).mem a := by
  intro t a
  have he : D.packet t.val t.property = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
  have done (k : ℕ) (lo : t.val.val+1 ≤ k) (hi : k ≤ packetTrials n d blocks) :
      (D.before m k).mem a = (D.visit p (D.before m t.val.val)).mem a := by
    induction lo with
    | refl => rw [D.before_visit m t.val t.property,he]
    | @step l prev ih =>
      let u : Fin (packetTrials n d blocks) := ⟨l,hi⟩
      by_cases ok : packetTrialValid u
      · rw [D.before_visit m u ok]
        have ne : p ≠ D.packet u ok := by
          intro eq
          have er : packetRowEquiv D.axis D.pair t = packetRowEquiv D.axis D.pair ⟨u,ok⟩ := Subtype.ext (he.trans eq)
          have ev := congrArg (fun k : {t : Fin (packetTrials n d blocks) // packetTrialValid t} => k.val.val)
            ((packetRowEquiv D.axis D.pair).injective er)
          change t.val.val = l at ev
          exact Nat.not_succ_le_self l (ev ▸ prev)
        exact (D.visit_other_bank p _ ne _ stride j).trans (ih (by omega))
      · rw [D.before_skip m u ok]
        exact ih (by omega)
  exact done _ t.val.isLt le_rfl

/-- The full selector, demand, and supply inputs of an owned vertex after the actual row scan. -/
theorem final_vertexAt (m : Memory w) (hw : 0 < w) (stride : bankWidth n b h K s ≤ D.stride)
    (p : Packet n d blocks) (row : p.1.1 D.axis = D.pair) (v : Vertex (n+1))
    (owned : vertexLabel p v D.axis = groupSymbol p D.axis D.high) :
    VertexAt (D.before m (packetTrials n d blocks)).mem (bankAt D.base D.stride p)
      (D.select p) v (D.demand p) (D.supply p) := by
  let t := (packetRowEquiv D.axis D.pair).symm ⟨p,row⟩
  have atVisit := image_vertexAt hw (bankAt D.base D.stride p) (D.before m t.val.val).mem (D.select p)
    D.axis (ownerBit D.axis p.1.2 D.high) v ((vertex_iff ..).mp owned) (D.demand p) (D.supply p)
  change VertexAt (D.visit p (D.before m t.val.val)).mem _ _ _ _ _ at atVisit
  constructor
  · intro j
    have bound : j.val < bankWidth n b h K s := by unfold bankWidth supplyBase; have := j.isLt; omega
    exact (congrArg Fin.val (D.final_word m stride p row ⟨_,bound⟩)).trans (atVisit.selector j)
  · intro e atV j
    have bound := (demandOffset_range (K := K) e j).2
    have below : demandOffset n b h K e j < bankWidth n b h K s := by unfold bankWidth; omega
    exact (congrArg Fin.val (D.final_word m stride p row ⟨_,below⟩)).trans (atVisit.demand e atV j)
  · intro e atV j
    exact (congrArg Fin.val (D.final_word m stride p row ⟨_,(supplyOffset_range (b := b) (D.select p) e j).2⟩)).trans
      (atVisit.supply e atV j)

end PacketRowData
end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPacketPreservation
section
/-! # Retaining already scattered vertices when both endpoint groups share a team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned Physical.VertexIndex VPVNP.MotifBase VPVNP.BurstRAM DiagonalResidueRAM Tally
open RoutingISA.OwnedVertex (bankAt)

/-- A reserved unused slot has no physical store. Its original word survives the list of opcodes. -/
theorem image_unused {w : ℕ} (ps : List Position) (dst : ℕ) (m : Memory w) (k : Fin ps.length)
    (none : ps[k].value = Option.none) : image ps dst m (dst+k.val) = m (dst+k.val) := by
  induction ps generalizing dst m with
  | nil => exact Fin.elim0 k
  | cons p ps ih =>
    refine Fin.cases ?_ (fun j => ?_) k none
    · intro h
      have e : p.value = Option.none := h
      rw [image,image_outside _ _ _ (Or.inl (by simp)),Position.write,e]
    · intro h
      have preserved := ih (dst+1) (p.write dst m) j h
      have other : p.write dst m (dst+1+j.val) = m (dst+1+j.val) := by
        cases p <;> simp [Position.write,Position.value,Function.update_of_ne (show dst+1+j.val ≠ dst by omega)]
      simpa [image,Nat.add_assoc,Nat.add_comm 1] using preserved.trans other

namespace PacketRowData

variable {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s)

private theorem visit_keeps_body (p : Packet n d blocks) (z : State w) (hw : 0 < w)
    (q : BodySlot n b h s) (bit : Bool)
    (ok : (ownedPosition (D.select p) D.axis (ownerBit D.axis p.1.2 D.high) (D.demand p) (D.supply p) q).value ∈
      ([some bit,none] : List (Option Bool)))
    (old : (z.mem (bankAt D.base D.stride p+selectorWidth n K h+(bodyOrder n b h s q).val)).val = bit.toNat) :
    ((D.visit p z).mem (bankAt D.base D.stride p+selectorWidth n K h+(bodyOrder n b h s q).val)).val = bit.toNat := by
  let base := bankAt D.base D.stride p
  let sel := image (selectorPositions (D.select p)) base z.mem
  let j := bodyOrder n b h s q
  have len : (D.body p).length = bodyWidth n b h s := List.length_ofFn
  let k : Fin (D.body p).length := ⟨j.val, by rw [len]; exact j.isLt⟩
  have state : (D.body p)[k].value ∈ ([some bit,none] : List (Option Bool)) := by
    simpa only [body,bodyPositions,List.getElem_ofFn,Fin.getElem_fin,k,j,Fin.eta,Equiv.symm_apply_apply] using ok
  change (image (D.body p) (base+selectorWidth n K h) sel (base+selectorWidth n K h+k.val)).val = bit.toNat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at state
  obtain assigned | skipped := state
  · rw [image_at _ _ _ k assigned]
    exact Nat.mod_eq_of_lt (bit.toNat_le.trans_lt (one_lt_pow₀ (by decide) hw.ne'))
  · rw [image_unused _ _ _ k skipped]
    have pre : (selectorPositions (D.select p)).length = selectorWidth n K h := List.length_ofFn
    have stay := image_outside (selectorPositions (D.select p)) base z.mem (a := base+selectorWidth n K h+k.val)
      (Or.inr (by rw [pre]; omega))
    exact (congrArg Fin.val stay).trans old

/-- Visiting the same packet from either symbol side preserves every previously correct
vertex lookup. Crossing and selector words are shared, and an unused local slot has no store. -/
theorem visit_preserves_vertexAt (p : Packet n d blocks) (v : Vertex (n+1)) (z : State w)
    (hw : 0 < w)
    (old : VertexAt z.mem (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p)) :
    VertexAt (D.visit p z).mem (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p) := by
  let base := bankAt D.base D.stride p
  constructor
  · intro j
    have body := image_outside (D.body p) (base+selectorWidth n K h) (image (selectorPositions (D.select p)) base z.mem)
      (a := base+j.val) (Or.inl (Nat.add_lt_add_left j.isLt base))
    exact (congrArg Fin.val body).trans ((selectorImage_stored z.mem base (D.select p) (one_lt_pow₀ (by decide) hw.ne')) j)
  · intro e atV j
    rw [← bodyOrder_end (s := s) e j,← Nat.add_assoc]
    apply D.visit_keeps_body p z hw (.inl (e,j))
    · simp only [ownedPosition]; split_ifs <;> simp [Position.value]
    · rw [Nat.add_assoc,bodyOrder_end]
      exact old.demand e atV j
  · intro e atV j
    let k : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le (D.select p) e s)⟩
    rw [show j.val = k.val from rfl,← bodyOrder_supply (b := b) e k,← Nat.add_assoc]
    apply D.visit_keeps_body p z hw (.inr (e,k))
    · simp only [ownedPosition,dite_eq_left (show k.val < payload (onEdge s) (D.select p).2 e from j.isLt)]
      split_ifs <;> simp [Position.value,k]
    · rw [Nat.add_assoc,bodyOrder_supply]
      exact old.supply e atV j

/-- Every prefix of a subsequent oriented row preserves a previously correct vertex. -/
theorem before_preserves_vertexAt (p : Packet n d blocks) (v : Vertex (n+1)) (m : Memory w) (hw : 0 < w)
    (stride : bankWidth n b h K s ≤ D.stride)
    (old : VertexAt m (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p))
    (k : ℕ) (hk : k ≤ packetTrials n d blocks) :
    VertexAt (D.before m k).mem (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p) := by
  apply D.before_invariant m (fun m => VertexAt m (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p)) old _ k hk
  intro q _ z previous
  by_cases eq : p = q
  · subst q; exact D.visit_preserves_vertexAt p v z hw previous
  constructor
  · intro j
    have bound : j.val < bankWidth n b h K s := by unfold bankWidth supplyBase; have := j.isLt; omega
    exact (congrArg Fin.val (D.visit_other_bank p q eq z stride ⟨_,bound⟩)).trans (previous.selector j)
  · intro e atV j
    have bound := (demandOffset_range (K := K) e j).2
    have below : demandOffset n b h K e j < bankWidth n b h K s := by unfold bankWidth; omega
    exact (congrArg Fin.val (D.visit_other_bank p q eq z stride ⟨_,below⟩)).trans (previous.demand e atV j)
  · intro e atV j
    exact (congrArg Fin.val (D.visit_other_bank p q eq z stride ⟨_,(supplyOffset_range (b := b) (D.select p) e j).2⟩)).trans
      (previous.supply e atV j)

end PacketRowData
end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPacketStage
section
/-! # Packet scatter and vertex stages from the installed side of an owned row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Cube.Physical.Owned Cube.Tally DiagonalResidueRAM VPVNP.BurstRAM Owned OwnedVertex

variable {w n b h K s : ℕ} (l : OwnedRowSetup.Layout)
variable (D : PacketRowData n l.d l.blocks b h K s)

/-- Fixed native packet scatter including its register initialization. -/
def packetStage (n b h K s : ℕ) : Code :=
  .seq (OwnedRowSetup.packet n b h K s) (rowLoop (packetCandidate n) (ownedPacket n b h K s))

/-- Cost of initializing and traversing the packet candidates with their actual callback. -/
def packetStageCost (n d blocks b h K s : ℕ) : ℕ :=
  (OwnedRowSetup.packet n b h K s).slots +
    ((∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then ownedPacketCost n b h K s else 1))+1)

/-- Common word-fit conditions for both the packet scatter and the later vertex pass. -/
structure PacketRoom (l : OwnedRowSetup.Layout) (w n b h K s frame : ℕ) : Prop where
  /-- Frame addresses and local mixed-radix operands. -/
  layout : l.Fits w n frame
  /-- Local packet counter bound fits. -/
  trials : packetTrials n l.d l.blocks < 2^w
  /-- Selector and physical vertex ranges fit the actual machine word. -/
  keys : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w
  /-- The fixed packet bank stride fits the machine word. -/
  stride : bankWidth n b h K s < 2^w
  /-- The packet bank has at least one physical position. -/
  positive : 0 < bankWidth n b h K s
  /-- The exclusive end of the full stable packet bank. -/
  bank : l.bank+(l.d*l.d)^(n+1)*2*l.blocks*bankWidth n b h K s ≤ 2^w

/-- Scalar and memory effects of the real setup, including all inputs subsequently
consumed by the packet scatter and the vertex-directory callback. -/
theorem preparePacketStage (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : PacketRoom l w n b h K s (pub 0).val)
    (base : D.base = l.bank) (stride : D.stride = bankWidth n b h K s) :
    TraceRun pub mac (OwnedRowSetup.packet n b h K s) r m [] (OwnedRowSetup.packet n b h K s).slots
      (fun t mt => packetReady (blocks := l.blocks) D.axis D.pair D.stride D.base 0 (.ofWords t mt) ∧
        readings t 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val ∧
        readings t 5 = n ∧ readings t 8 = selectorWidth n K h ∧
        readings t 9 = Fintype.card (Selector n K h) ∧
        (∀ j, OwnedRowSetup.Held j → readings t j = readings r j) ∧ mt = m) := by
  have count : Fintype.card (Selector n K h) < 2^w := (le_max_left ..).trans_lt fit.keys
  have width : selectorWidth n K h < 2^w := (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)).trans_lt count
  apply (traceRun_unsigned (OwnedRowSetup.packet_run pub mac r m l D.axis D.pair b h K s loaded fit.layout
    fit.trials width count fit.stride entry.zero entry.one entry.axis entry.left entry.right)
    (OwnedRowSetup.packet_unsigned n b h K s)).mono le_rfl
  rintro t mt ⟨ready,dim,bits,choices,keep,memory⟩
  refine ⟨stride ▸ base ▸ ready,(keep 3 (by decide)).trans group,dim,bits,choices,keep,?_⟩
  exact funext fun j => Fin.ext (congrFun memory j)

/-- A strict-side packet scatter entered directly from the outer symbol pair.
Only actual selected packets supply private choices or update the bank. -/
theorem packetStage_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (sel : r 36 = word w D.selector) (cross : r 37 = word w D.crossing)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : PacketRoom l w n b h K s (pub 0).val)
    (base : D.base = l.bank) (stride : D.stride = bankWidth n b h K s)
    (prepared : D.PreparedRow src m) :
    TraceRun pub mac (packetStage n b h K s) r m (rowChoices packetTrialValid D.choices)
      (packetStageCost n l.d l.blocks b h K s) (fun t mt =>
        let z := D.before m (packetTrials n l.d l.blocks)
        Keeps r t ∧ t 36 = word w z.sel ∧ t 37 = word w z.cross ∧ mt = z.mem) := by
  let z := D.before m (packetTrials n l.d l.blocks)
  let post (t : Bank w) (mt : Memory w) := Keeps r t ∧ t 36 = word w z.sel ∧ t 37 = word w z.cross ∧ mt = z.mem
  have first := preparePacketStage l D pub mac r m entry group loaded fit base stride
  have run := first.seq (Q := post) (fun u mu hi => by
    obtain ⟨ready,owner,dim,bits,card,keep,hm⟩ := hi
    subst mu
    have en : D.Entry u m := ⟨ready,owner,(keep 4 (by decide)).trans entry.axis,dim,bits,card,
      (Fin.ext (keep 36 (by decide))).trans sel,(Fin.ext (keep 37 (by decide))).trans cross⟩
    have low : selectorWidth n K h ≤ D.stride := by rw [stride]; unfold bankWidth supplyBase; omega
    have bank : D.base+(l.d*l.d)^(n+1)*2*l.blocks*D.stride ≤ 2^w := by rw [base,stride]; exact fit.bank
    apply (D.scatterRow_run pub mac src u m en prepared (stride ▸ fit.positive) low bank fit.keys).mono le_rfl
    intro t mt result
    exact ⟨keeps_setup_loop keep result.low,result.selector,result.crossing,result.memory⟩)
  simpa only [packetStage,packetStageCost,post,z,List.nil_append] using run

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexStage
section
/-! # Writing the owned vertices from the actual packet-bank selector words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Cube.Physical.Owned Cube.Tally VPVNP.BurstRAM Owned OwnedVertex

/-- Initialize the mixed-radix iterator and emit the vertices on this side of the row. -/
def vertexStage (n b h K s : ℕ) : Code := .seq (OwnedRowSetup.packet n b h K s) (vertexRow n)

/-- Tick allowance for preparation, packet selection, and the actual three-word vertex records. -/
def vertexStageCost (n d blocks b h K s : ℕ) : ℕ :=
  (OwnedRowSetup.packet n b h K s).slots + ((∑ t : Fin (packetTrials n d blocks),
    (6*n+22 + if packetTrialValid t then 2+emitPacketCost n (selectorWidth n K h) else 1))+1)

/-- The vertex row has an unsigned trace and keeps both routed stream cursors. -/
theorem vertexRow_frame (n : ℕ) : (vertexRow n).unsigned = true ∧ (vertexRow n).keeps 36 = true ∧
    (vertexRow n).keeps 37 = true := by
  obtain ⟨u,c36,c37⟩ := packetCandidate_frame n
  change ((packetCandidate n).unsigned && true) = true ∧
    ((packetCandidate n).keeps 36 && true) = true ∧ ((packetCandidate n).keeps 37 && true) = true
  simpa only [Bool.and_true] using And.intro u (And.intro c36 c37)

/-- The complete vertex stage is deterministic. In particular the selector already in
addressed memory determines every directory word on any returning path. -/
theorem vertexStage_deterministic (n b h K s : ℕ) : (vertexStage n b h K s).deterministic = true := by
  change ((OwnedRowSetup.packet n b h K s).deterministic && ((packetCandidate n).deterministic && true)) = true
  simp [OwnedRowSetup.packet_deterministic,packetCandidate_deterministic]

/-- Installed selector bits produce the exact dense vertex directory. The row advances only
its output cursor among the outer control registers. Both routed stream cursors survive. -/
theorem vertexStage_run {w n b h K s : ℕ} (l : OwnedRowSetup.Layout)
    (D : PacketRowData n l.d l.blocks b h K s) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (out : ℕ) (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : PacketRoom l w n b h K s (pub 0).val)
    (base : D.base = l.bank) (stride : D.stride = bankWidth n b h K s) (output : readings r 7 = out)
    (bankRoom : D.base+(l.d*l.d)^(n+1)*2*l.blocks*D.stride ≤ out)
    (directoryRoom : out+(2*l.blocks*(l.d.choose 2)^n)*(3*2^n) < 2^w)
    (stored : ∀ p : Packet n l.d l.blocks, p.1.1 D.axis = D.pair →
      SelectorRead.Stored (readings m) (bankAt D.base D.stride p) (D.select p)) :
    TraceRun pub mac (vertexStage n b h K s) r m [] (vertexStageCost n l.d l.blocks b h K s) (fun t mt =>
      (∀ j, Control j → j ≠ 7 → t j = r j) ∧ t 36 = r 36 ∧ t 37 = r 37 ∧
      readings t 7 = out+(2*l.blocks*(l.d.choose 2)^n)*(3*2^n) ∧
      readings mt = (rowImage (blocks := l.blocks) D.axis D.pair D.high D.base D.stride
        (selectorWidth n K h) out (readings m) (packetTrials n l.d l.blocks)).2) := by
  have width : selectorWidth n K h ≤ w := Nat.clog_le_of_le_pow ((le_max_left ..).trans fit.keys.le)
  have within : selectorWidth n K h ≤ D.stride := by rw [stride]; unfold bankWidth supplyBase; omega
  have small : 3 < 2^w := by have h := fit.layout.primary; omega
  have valid (p : Packet n l.d l.blocks) (hp : p.1.1 D.axis = D.pair) :
      SelectorRead.Valid (readings m) (bankAt D.base D.stride p) (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
    have word := stored p hp
    refine ⟨fun j hj => ?_,word.rank ▸ (selectorOrder n K h (D.select p)).isLt⟩
    rw [word ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)
  change TraceRun pub mac (.seq _ _) r m ([] ++ []) (_ + _) _
  apply (preparePacketStage l D pub mac r m entry group loaded fit base stride).seq
  rintro u mu ⟨ready,owner,dim,bits,choices,keep,hm⟩
  subst mu
  have tested := vertexRow_run pub mac D.axis D.pair D.high D.base D.stride out (selectorWidth n K h)
    (Fintype.card (Selector n K h)) u m ready owner ((keep _ (by decide)).trans entry.axis) dim
    ((keep _ (by decide)).trans output) bits choices (stride ▸ fit.positive) width within bankRoom
    directoryRoom fit.trials ((le_max_right ..).trans fit.keys.le) small
  obtain ⟨unsigned,c36,c37⟩ := vertexRow_frame n
  obtain ⟨es,t,mt,run,ok,cost,image,cursor,_,low⟩ := traceRun_unsigned (tested.complete valid) unsigned
  refine ⟨es,t,mt,run,ok,cost,?_,(run.keepsReg c36).trans (Fin.ext (keep _ (by decide))),
    (run.keepsReg c37).trans (Fin.ext (keep _ (by decide))),cursor,image⟩
  intro j hj h7
  have bounds := (by decide : ∀ j : Reg, Control j → j.val < 24 ∧ j ≠ 18 ∧ OwnedRowSetup.Held j) j hj
  exact Fin.ext ((low j bounds.1 h7 bounds.2.1).trans (keep j bounds.2.2))

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamCheckedRowClock
section
/-! # Fixed-format bound on the native checked row clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open RoutingISA Physical

variable {n d : ℕ}

/-- The strict scatter and vertex passes each prepare the packet frame. Both
singleton orientations load their frame and perform the two three-tick swaps. -/
def strictSetupSlots (n b h K s : ℕ) :=
  2*(OwnedRowSetup.packet n b h K s).slots + 2*OwnedRowSetup.single.slots + 6

/-- Fixed allowance for scatter, directory and local tally setup plus the two final
guards of the clear and comparison loops and the strict tally's final register swap. -/
def roleFixed (n b h K s : ℕ) (tallySetup tallyFinish : Code) :=
  strictSetupSlots n b h K s + tallySetup.slots + tallyFinish.slots + 5

/-- Four ticks to clear a coordinate, then the actual comparison body and its guard. -/
def coordinateTicks := 4+(CubeLengths.rowBody.slots+1)

/-- Each scanned coordinate costs thirteen ticks across initialization and comparison. -/
theorem coordinateTicks_eq : coordinateTicks = 13 := by decide

/-- The per-role native clock with its separate strict/diagonal setups, all three
candidate loops, zeroing of the local tallies and the final comparison. -/
def checkedRoleTicks (blocks b h K s : ℕ) (tallySetup tallyFinish : Code) (i : Fin (n+1)) (u v : Fin d) :=
  (if u = v then OwnedRowSetup.single.slots else strictSetupSlots n b h K s) +
    tallySetup.slots + (4*(n+1)+1) + tallyFinish.slots + ((n+1)*(CubeLengths.rowBody.slots+1)+1) +
    (if u = v then 0 else 3) + scatterRoleTicks blocks b h K s i u v + tallyTicks blocks b h K i u v +
    vertexTicks n d blocks K h u v

/-- The strict preparation cost bounds both roles, including the single diagonal orientation. -/
theorem checkedRoleTicks_le (blocks b h K s : ℕ) (tallySetup tallyFinish : Code) (i : Fin (n+1)) (u v : Fin d) :
    checkedRoleTicks blocks b h K s tallySetup tallyFinish i u v ≤
      nativeRoleTicks blocks b h K s (roleFixed n b h K s tallySetup tallyFinish) coordinateTicks i u v := by
  have fixed : (if u = v then OwnedRowSetup.single.slots else strictSetupSlots n b h K s) ≤
      strictSetupSlots n b h K s := by
    split_ifs <;> simp only [strictSetupSlots] <;> omega
  have swap : (if u = v then 0 else 3) ≤ 3 := by split_ifs <;> decide
  simp only [checkedRoleTicks,nativeRoleTicks,roleFixed,coordinateTicks,Nat.mul_add,Nat.mul_comm 4 (n+1)]
  omega

/-- Coefficient in the team clock. Every quantity in it is fixed once the packet
format and tally setup instructions are fixed, independently of the label count and padding. -/
def formatCoefficient (n b h K s : ℕ) (tallySetup tallyFinish : Code) :=
  TeamRowPrepare.setup.slots+1 + TeamRowPrepare.prepare.slots+5 +
    nativeProbe n K h (roleFixed n b h K s tallySetup tallyFinish) coordinateTicks +
    1000000*nativeBit n b h K s

private theorem absorb_clock (setup Q V Z X : ℕ) (positive : 0 < Z) :
    setup+(Q*Z+V*(1000000*X/256))+1 ≤ (setup+1+Q+1000000*V)*(Z+X) := by
  have init := Nat.le_mul_of_pos_right (setup+1) positive
  have raw := Nat.mul_le_mul_left V (Nat.div_le_self (1000000*X) 256)
  have rearrange : (setup+1+Q+1000000*V)*(Z+X) = (setup+1)*Z + Q*Z + V*(1000000*X) +
      ((setup+1)*X+Q*X+(1000000*V)*Z) := by ring
  rw [rearrange]
  omega

/-- For a passing physical schedule, the team clock is at most a format-dependent
multiple of `Z⁴+X₀`. The owner queries, row cost and both capacity comparisons are
those used by the native programs. -/
theorem checkedTeamTicks_le {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d = l.groups)
    (ht : dispatch.teamID = team.val) (X s : ℕ) (tallySetup tallyFinish : Code)
    (positive : 0 < h*b) (groups : 0 < l.groups)
    (pass : (TeamBudget.Layout.mk (teams.r+1) X teams.totals).Passes mem) :
    TeamRows.ticks dispatch (fun u => mem (teams.owners+u))
      (roleAt (checkedRoleTicks blocks b h K s tallySetup tallyFinish D.1 : Fin l.groups → Fin l.groups → ℕ)) ≤
      formatCoefficient n b h K s tallySetup tallyFinish*((l.groups^(n+1))^4+X) := by
  let F := roleFixed n b h K s tallySetup tallyFinish
  let U := TeamRowPrepare.setup.slots+1
  let Q := TeamRowPrepare.prepare.slots+5+nativeProbe n K h F coordinateTicks
  let V := nativeBit n b h K s
  let Z := (l.groups^(n+1))^4
  have cap := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).1 (pass.1 team.val team.isLt)
  have run := nativeTeamTicks_le result image team dispatch hd ht X s F coordinateTicks _ positive
    (fun u v => (roleAt_pair _ u v).le.trans (checkedRoleTicks_le blocks b h K s tallySetup tallyFinish D.1 u v)) cap
  apply run.trans
  have cEq : formatCoefficient n b h K s tallySetup tallyFinish = U+Q+1000000*V := by
    dsimp only [formatCoefficient,F,U,Q,V]
    omega
  rw [cEq]
  exact absorb_clock TeamRowPrepare.setup.slots Q V Z X (pow_pos (pow_pos groups _) _)

/-- The role cost of the actual local checker, including its strict-only register swap. -/
def physicalRoleTicks (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  checkedRoleTicks blocks b h K s (LocalRow.setup n b h K s) LocalRow.finish i u v

/-- The actual packet and tally instruction tables determine a single constant. -/
def physicalCoefficient (n b h K s : ℕ) :=
  formatCoefficient n b h K s (LocalRow.setup n b h K s) LocalRow.finish

/-- Counting only the two unfixed label tails gives the stronger native bound
`formatCoefficient*(Z²+X₀)` for the physically assembled scatter, check and directory loops. -/
theorem checkedTeamTicks_le_sq {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d = l.groups)
    (ht : dispatch.teamID = team.val) (X s : ℕ) (positive : 0 < h*b) (groups : 0 < l.groups)
    (pass : (TeamBudget.Layout.mk (teams.r+1) X teams.totals).Passes mem) :
    TeamRows.ticks dispatch (fun u => mem (teams.owners+u))
      (roleAt (physicalRoleTicks blocks b h K s D.1 : Fin l.groups → Fin l.groups → ℕ)) ≤
      physicalCoefficient n b h K s*((l.groups^(n+1))^2+X) := by
  let U := TeamRowPrepare.setup.slots
  let overhead := TeamRowPrepare.prepare.slots+5
  let F := roleFixed n b h K s (LocalRow.setup n b h K s) LocalRow.finish
  let Q := nativeProbe n K h F coordinateTicks
  let V := nativeBit n b h K s
  let Z := (l.groups^(n+1))^2
  let role : Fin l.groups → Fin l.groups → ℕ := physicalRoleTicks blocks b h K s D.1
  let owner (u : Fin l.groups) := mem (teams.owners+u.val)
  have rows (u v : Fin l.groups) : role u v ≤ Q*(l.groups^n)^2+V*rowRaw blocks (h*b) D.1 u v :=
    (checkedRoleTicks_le blocks b h K s _ _ D.1 u v).trans (nativeRoleTicks_le_trials _ _ _ _ _ _ _ _ u v positive)
  have clock := teamClock_le_sq blocks (h*b) D.1 owner team.val overhead Q V role rows
  have raw : ownedRaw owner team.val (blocks*(h*b)) D.1 ≤ 1000000*X/256 :=
    (ownedRaw_le_stored result image team).trans (pass.1 team.val team.isLt)
  have clock' := clock.trans (Nat.add_le_add_left (Nat.mul_le_mul_left V raw) _)
  have coeff : physicalCoefficient n b h K s = U+1+(overhead+Q)+1000000*V := by
    dsimp only [physicalCoefficient,formatCoefficient,U,overhead,Q,F,V]
    omega
  rw [TeamRows.ticks,hd,ht,linear_teamClock l.groups (fun u => mem (teams.owners+u)) (roleAt role) team.val overhead]
  simp only [roleAt_pair]
  rw [coeff]
  exact (Nat.add_le_add_right (Nat.add_le_add_left clock' U) 1).trans
    (absorb_clock U (overhead+Q) V Z X (pow_pos (pow_pos groups _) _))

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRowClockEventually
section
/-! # Eventual exterior-width clock of the actual owned-row traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical GroupWeights TeamScales Filter

/-- At the rounded group scales, even one processor's exterior width covers
all ordered endpoint-label candidates once the processor length is large. -/
theorem eventually_labelSquare_le_exterior {α ξ : ℝ} (hα : 0 < α) (a : ℕ)
    (gap : 8*α*a < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → ((alphabet α k)^a)^2 ≤ exterior ξ r k := by
  have pos : 0 < 1-ξ := lt_of_le_of_lt (by positivity) gap
  filter_upwards [eventually_labelCount_power hα a 2, eventually_rpow_gap gap 2,
    eventually_exterior_volume_lower pos] with k labels room exteriorRoom
  have eq : 4*α*a*(2 : ℕ) = 8*α*a := by push_cast; ring
  rw [eq] at labels
  intro r hr
  have h := exteriorRoom r 1 hr le_rfl
  rw [Nat.mul_one] at h
  have le : (labelCount α a k : ℝ)^2 ≤ exterior ξ r k := by linarith only [labels,room,h]
  simp only [labelCount,Nat.cast_pow] at le
  exact_mod_cast le

universe u v

/-- For a fixed packet identity, every sufficiently large processor length
gives a clock at most a fixed multiple of `X₀` on every physical team. The
capacity guard follows from the balanced labels and the actual passing lengths. -/
theorem eventually_physicalTeamTicks {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (gap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r : ℕ) (l : GroupWeights.Layout) (teams : TeamNative.Layout) (blocks : ℕ)
      (orig mem : ℕ → ℕ) (A : Type v) [Fintype A] (D : LengthDeclaration n l.groups)
      (select : Packet n l.groups blocks → Selector n p.K p.h)
      (label : Fin l.cells → Label (n+1) l.groups) (recv : A → Fin l.cells) (w : A → ℕ),
      1 ≤ r → (teams.r+1 : ℝ) ≤ (k : ℝ)^(2*α) → l.groups = alphabet α k →
      blocks = blocksFor (exterior ξ r k*(teams.r+1) : ℕ) (p.h*p.b) (l.groups^(n+1)) →
      ScheduleResult l teams orig mem → PhysicalImage l orig blocks p.b p.K p.h D label recv w →
      passesLengths p.b p.s select D →
      (∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
        4*((exterior ξ r k*(teams.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ)) →
      (∑ a, w a) ≤ 3*(teams.r+1)*r*literal α k →
      ∀ (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout),
      dispatch.d = l.groups → dispatch.teamID = team.val →
      TeamRows.ticks dispatch (fun u => mem (teams.owners+u))
        (roleAt (physicalRoleTicks blocks p.b p.h p.K p.s D.1 : Fin l.groups → Fin l.groups → ℕ)) ≤
        2*physicalCoefficient n p.b p.h p.K p.s*exterior ξ r k := by
  have gap' : 8*α*((n+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using gap
  filter_upwards [p.eventually_budget_passes hη fixed hα hξ gap,
    eventually_labelSquare_le_exterior hα (n+1) gap', eventually_ge_atTop 1] with k budget labels hk
  intro r l teams blocks orig mem A _ D select label recv w hr hR groups blockCount result image pass balanced data
    team dispatch hd ht
  have ok := budget r l teams blocks orig mem A D select label recv w hr hR groups blockCount result image pass balanced data
  have pos : 0 < l.groups := groups ▸ Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk : (0:ℝ) < k) _)
  have volume : (l.groups^(n+1))^2 ≤ exterior ξ r k := groups ▸ labels r hr
  apply (checkedTeamTicks_le_sq result image team dispatch hd ht (exterior ξ r k) p.s p.blockPositive pos ok).trans
  calc
    _ ≤ physicalCoefficient n p.b p.h p.K p.s*(exterior ξ r k+exterior ξ r k) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right volume _)
    _ = _ := by ring

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRowClockStages
section
/-! # Identification of the accepted row clock with the assembled native stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open RoutingISA RoutingISA.OwnedStages Physical

variable {n d blocks b h K s : ℕ}

/-- Charged ticks of the concrete local strict-row check, including the swap
which restores the sorted endpoint registers. -/
def strictCheckTicks (i : Fin (n+1)) (sym : Symbols d) (blocks b h K s : ℕ) :=
  (LocalRow.setup n b h K s).slots + (4*(n+1)+1) + DeclaredRow.strictCost i sym blocks b K h +
    3 + LocalRow.finish.slots + ((n+1)*(CubeLengths.rowBody.slots+1)+1)

/-- The diagonal check has one ordered scalar pass and leaves the symbol pair in place. -/
def diagonalCheckTicks (i : Fin (n+1)) (u : Fin d) (blocks b h K s : ℕ) :=
  (LocalRow.setup n b h K s).slots + (4*(n+1)+1) +
    (4+SingleTally.rowCost i u u (blocks*(h*b))) +
    LocalRow.finish.slots + ((n+1)*(CubeLengths.rowBody.slots+1)+1)

private theorem singleStage_ticks (D : Scatter.SingleRowData n d (blocks*(h*b))) :
    singleStageCost D = OwnedRowSetup.single.slots + singleTicks blocks (h*b) D.axis D.left D.right := rfl

/-- Both local sides of a strict pair have the cost of the actual packet stage,
the two initialized singleton stages with their swaps, the vertex stage, and the
local strict declaration check. -/
theorem strict_stage_cost (i : Fin (n+1)) (sym : Symbols d)
    (first second : Scatter.SingleRowData n d (blocks*(h*b)))
    (axis : first.axis = i ∧ second.axis = i) (left : first.left = sym.val.1 ∧ second.left = sym.val.2)
    (right : first.right = sym.val.2 ∧ second.right = sym.val.1) :
    let ticks := (packetStageCost n d blocks b h K s +
      (singleStageCost first + (3+(singleStageCost second+3))) + vertexStageCost n d blocks b h K s) +
      strictCheckTicks i sym blocks b h K s
    physicalRoleTicks blocks b h K s i sym.val.1 sym.val.2 = ticks ∧
      physicalRoleTicks blocks b h K s i sym.val.2 sym.val.1 = ticks := by
  dsimp only
  have pk : packetStageCost n d blocks b h K s =
      (OwnedRowSetup.packet n b h K s).slots + packetTicks n d blocks b h K s := rfl
  have vertex : vertexStageCost n d blocks b h K s = (OwnedRowSetup.packet n b h K s).slots +
      packetScan n d blocks (2+OwnedVertex.emitPacketCost n (Tally.selectorWidth n K h)) := rfl
  rw [pk,vertex,singleStage_ticks first,singleStage_ticks second,axis.1,axis.2,left.1,left.2,right.1,right.2]
  obtain ⟨t1,t2⟩ := tallyTicks_strict blocks b h K i sym
  simp only [physicalRoleTicks,checkedRoleTicks,strictSetupSlots,scatterRoleTicks,vertexTicks,
    strictCheckTicks,sym.property.ne,sym.property.ne',ite_false,t1,t2]
  constructor <;> omega

/-- A repeated-symbol pair has one initialized singleton stage and one local
diagonal declaration check, independent of the unvisited packet directory. -/
theorem diagonal_stage_cost (i : Fin (n+1)) (u : Fin d) (row : Scatter.SingleRowData n d (blocks*(h*b)))
    (axis : row.axis = i) (left : row.left = u) (right : row.right = u) :
    physicalRoleTicks blocks b h K s i u u = singleStageCost row + diagonalCheckTicks i u blocks b h K s := by
  rw [singleStage_ticks,axis,left,right]
  simp only [physicalRoleTicks,checkedRoleTicks,scatterRoleTicks,tallyTicks,vertexTicks,diagonalCheckTicks,ite_true]
  omega

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTrialPrefix
section
/-! # Resident slices before and at a physical row trial -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open VPVNP.BurstRAM

/-- The data emitted by the first `k` trials, including the empty contributions
of rejected candidates. -/
def trialPrefix {α : Type*} {N : ℕ} (emit : Fin N → List α) (k : ℕ) : List α :=
  ((List.finRange N).take k).flatMap emit

/-- Including one more finite trial appends its whole local contribution. -/
theorem trialPrefix_step {α : Type*} {N : ℕ} (emit : Fin N → List α) (t : Fin N) :
    trialPrefix emit (t.val+1) = trialPrefix emit t.val ++ emit t := by
  simp only [trialPrefix,List.take_succ_eq_append_getElem (i := t.val) (l := List.finRange N) (by simp),
    List.getElem_finRange,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

/-- At the final counter the prefix contains the complete ordered stream. -/
theorem trialPrefix_full {α : Type*} {N : ℕ} (emit : Fin N → List α) :
    trialPrefix emit N = (List.finRange N).flatMap emit := by
  rw [trialPrefix,List.take_of_length_le (by simp)]

/-- The exact split at the native trial, with rejected trials contributing an empty list. -/
theorem trialPrefix_split {α : Type*} {N : ℕ} (emit : Fin N → List α) (t : Fin N) :
    (List.finRange N).flatMap emit = trialPrefix emit t.val ++ emit t ++ ((List.finRange N).drop (t.val+1)).flatMap emit := by
  rw [← trialPrefix_step,trialPrefix,← List.flatMap_append,List.take_append_drop]

/-- Bits at their concrete shared-memory addresses, with all reads inside the
protected source region and representable in the actual word width. -/
structure Resident {w : ℕ} (src : Set ℕ) (m : Memory w) (base : ℕ) (xs : List Bool) : Prop where
  bits : BitsAt m base xs
  addresses : ∀ j < xs.length, base+j ∈ src ∧ base+j < 2^w

/-- The empty interval needs no memory reads. -/
theorem Resident.nil {w : ℕ} (src : Set ℕ) (m : Memory w) (base : ℕ) : Resident src m base [] :=
  ⟨fun j => Fin.elim0 j,fun _ h => (Nat.not_lt_zero _ h).elim⟩

/-- A constituent interval retains both its actual bits and the address bounds. -/
theorem Resident.slice {w : ℕ} {src : Set ℕ} {m : Memory w} {base : ℕ} (pre own post : List Bool)
    (h : Resident src m base (pre++own++post)) : Resident src m (base+pre.length) own := by
  refine ⟨BitsAt.slice pre own post h.bits,?_⟩
  intro j hj
  simpa only [Nat.add_assoc] using h.addresses (pre.length+j) (by simp; omega)

/-- Protected source words remain resident in every memory agreeing there. -/
theorem Resident.congr {w : ℕ} {src : Set ℕ} {m mt : Memory w} {base : ℕ} {xs : List Bool}
    (h : Resident src m base xs) (same : ∀ j ∈ src, mt j = m j) : Resident src mt base xs :=
  ⟨fun j => (same _ (h.addresses j.val j.isLt).1).trans (h.bits j),h.addresses⟩

/-- The trial at `t` is resident precisely at the base plus the length of all preceding emitted bits. -/
theorem Resident.atTrial {w N : ℕ} {src : Set ℕ} {m : Memory w} {base : ℕ}
    (emit : Fin N → List Bool) (t : Fin N) (h : Resident src m base ((List.finRange N).flatMap emit)) :
    Resident src m (base+(trialPrefix emit t.val).length) (emit t) :=
  Resident.slice _ _ _ ((trialPrefix_split emit t) ▸ h)

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPacketPrepared
section
/-! # Feeding every native packet trial from the common row streams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- Actual bits emitted by this candidate, or the empty list when it is rejected. -/
def trialWords (f : Packet n d blocks → List Bool) (t : Fin (packetTrials n d blocks)) : List Bool :=
  (packetTrial D.axis D.pair t).toList.flatMap f

/-- Concatenating all trial words preserves the order of the accepted packet visits. -/
theorem all_words (f : Packet n d blocks → List Bool) :
    (List.finRange (packetTrials n d blocks)).flatMap (D.trialWords f) =
      (packetVisits blocks D.axis D.pair).flatMap f := by
  simp only [packetVisits,List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
  rfl

/-- The actual native cursors after any prefix equal their starting addresses
plus the lengths of the selector and crossing streams emitted by precisely those trials. -/
theorem before_cursors (m : Memory w) (k : ℕ) (hk : k ≤ packetTrials n d blocks) :
    (D.before m k).sel = D.selector+(trialPrefix (D.trialWords (selectorStream ∘ D.select)) k).length ∧
    (D.before m k).cross = D.crossing+(trialPrefix (D.trialWords (fun p => crossingStream b (D.select p) D.axis (D.supply p))) k).length := by
  induction k with
  | zero => simp [before,trialPrefix]
  | succ k ih =>
    let t : Fin (packetTrials n d blocks) := ⟨k,hk⟩
    have tv : t.val = k := rfl
    obtain ⟨hsel,hcross⟩ := ih (by omega)
    by_cases ok : packetTrialValid t
    · rw [D.before_visit m t ok,trialPrefix_step _ t,trialPrefix_step _ t]
      simp only [visit,trialWords,packetTrial,dite_eq_left ok,Option.toList_some,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.length_append,Function.comp_apply,selectorStream_length,
        crossingStream_length,tv,hsel,hcross,crossLength,Nat.add_assoc,true_and]
    · rw [D.before_skip m t ok,trialPrefix_step _ t,trialPrefix_step _ t]
      simpa only [trialWords,packetTrial,dite_eq_right ok,Option.toList_none,List.flatMap_nil,List.append_nil] using ⟨hsel,hcross⟩

/-- At row exit the crossing cursor is the actual entry address for the first
singleton orientation. The selector cursor has consumed the entire selector prefix. -/
theorem final_cursors (m : Memory w) :
    (D.before m (packetTrials n d blocks)).sel = D.selector+((packetVisits blocks D.axis D.pair).flatMap (selectorStream ∘ D.select)).length ∧
    (D.before m (packetTrials n d blocks)).cross = D.crossing+((packetVisits blocks D.axis D.pair).flatMap
      (fun p => crossingStream b (D.select p) D.axis (D.supply p))).length := by
  simpa only [trialPrefix_full,all_words] using D.before_cursors m _ le_rfl

/-- Complete resident input lists and separated packet banks prepare every valid
trial, including trials after skipped candidates and after earlier packet writes. -/
theorem preparedRow_of_streams (src : Set ℕ) (m : Memory w)
    (sels : Resident src m D.selector ((packetVisits blocks D.axis D.pair).flatMap (selectorStream ∘ D.select)))
    (cross : Resident src m D.crossing ((packetVisits blocks D.axis D.pair).flatMap
      (fun p => crossingStream b (D.select p) D.axis (D.supply p))))
    (dest : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ j < bankWidth n b h K s,
      RoutingISA.OwnedVertex.bankAt D.base D.stride p+j ∉ src ∧ RoutingISA.OwnedVertex.bankAt D.base D.stride p+j < 2^w) :
    D.PreparedRow src m := by
  rw [← D.all_words] at sels cross
  intro t ok
  let p := D.packet t ok
  let c := D.cursor p (D.before m t.val)
  let ps := selectorPositions (D.select p) ++ D.body p
  have psel : ps.filterMap Position.selectorBit = selectorStream (D.select p) := by
    simp only [ps,List.filterMap_append,(selector_streams _).1,body,body_selector_nil,List.append_nil]
  have pcross : ps.filterMap Position.crossBit = crossingStream b (D.select p) D.axis (D.supply p) := by
    simp only [ps,List.filterMap_append,(selector_streams _).2,body,body_cross_stream,List.nil_append]
  have plen : ps.length = bankWidth n b h K s := by
    simp only [ps,List.length_append,selectorPositions,body,bodyPositions,List.length_ofFn,bodyWidth,
      bankWidth,supplyBase,Nat.add_assoc]
  obtain ⟨csel,ccross⟩ := D.before_cursors m t.val t.isLt.le
  have selAt : Resident src m c.selector (ps.filterMap Position.selectorBit) := by
    change Resident src m (D.before m t.val).sel _
    rw [psel,csel]
    simpa only [trialWords,packetTrial,dite_eq_left ok,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,Function.comp_apply] using Resident.atTrial _ t sels
  have crossAt : Resident src m c.crossing (ps.filterMap Position.crossBit) := by
    change Resident src m (D.before m t.val).cross _
    rw [pcross,ccross]
    simpa only [trialWords,packetTrial,dite_eq_left ok,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
      List.append_nil] using Resident.atTrial _ t cross
  exact prepared_of_streams src ps c m selAt.bits crossAt.bits selAt.addresses crossAt.addresses
    (fun j hj => dest p (packetRowEquiv D.axis D.pair ⟨t,ok⟩).property j (plen ▸ hj))

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterSinglePrepared
section
/-! # Feeding native singleton trials from their ordered row interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM

variable {w n d blocks width : ℕ} (D : SingleRowData n d (blocks*width))

/-- Total label-indexed input for the singleton row machine obtained from an
assignment on the genuine singleton slots. Only pairs with an equal coordinate
reach a singleton visit. -/
def extendSlots (single : SingleSlot n d blocks width → Bool) (uv : Label (n+1) d × Label (n+1) d)
    (j : Fin (blocks*width)) : Bool :=
  if h : ¬∀ i, uv.1 i ≠ uv.2 i then single (⟨uv,h⟩,j) else false

/-- Restricting the extended bits to a physical singleton recovers its exact input word. -/
theorem extendSlots_apply (single : SingleSlot n d blocks width → Bool) (z : SingleSlot n d blocks width) :
    extendSlots single z.1.val z.2 = single z := by
  simp only [extendSlots,dite_eq_left z.1.property]

/-- The prescribed bit of one genuine singleton slot. -/
def slotBit (z : SingleSlot n d blocks width) : Bool := D.value z.1.val z.2

/-- The crossing words consumed by this trial. Diagonal bits are private. -/
def trialWords (t : Fin (singlePairTrials n d)) : List Bool :=
  if D.selected t ∧ D.left ≠ D.right then D.bits t else []

/-- The ordered singleton words actually copied by this row, empty on the diagonal. -/
def crossingWords := if D.left = D.right then [] else (singleVisits blocks width D.axis D.left D.right).map D.slotBit

/-- Filtering one trial's slot offsets emits precisely the selected singleton bits. -/
theorem candidate_bits (t : Fin (singlePairTrials n d)) :
    (((List.finRange (blocks*width)).filterMap (singleTrial D.axis D.left D.right t)).map D.slotBit) =
      if D.selected t then D.bits t else [] := by
  by_cases ok : D.selected t
  · rw [ite_eq_left ok]
    let f := fun j : Fin (blocks*width) => (singleOrderedEquiv blocks width D.axis D.left D.right (⟨t,ok⟩,j)).val
    have eq := (List.filterMap_eq_map_iff_forall_eq_some (f := singleTrial D.axis D.left D.right t)
      (g := f) (l := List.finRange (blocks*width))).mpr (fun j _ => by simp only [singleTrial,dite_eq_left ok]; rfl)
    rw [eq,List.map_map,bits,List.ofFn_eq_map]
    rfl
  · have skipped : (List.finRange (blocks*width)).filterMap (singleTrial D.axis D.left D.right t) = ([] : List (SingleSlot n d blocks width)) :=
      List.filterMap_eq_nil_iff.mpr (fun _ _ => by simp only [singleTrial,dite_eq_right ok])
    rw [ite_eq_right ok,skipped,List.map_nil]

private theorem all_words : (List.finRange (singlePairTrials n d)).flatMap D.trialWords = D.crossingWords := by
  by_cases eq : D.left = D.right
  · simp [crossingWords,eq,trialWords]
  · rw [crossingWords,ite_eq_right eq,singleVisits,List.map_flatMap]
    apply List.flatMap_congr
    intro t _
    rw [D.candidate_bits]
    by_cases yes : D.selected t
    · rw [trialWords,ite_eq_left ⟨yes,eq⟩,ite_eq_left yes]
    · rw [trialWords,ite_eq_right (fun h => yes h.1),ite_eq_right yes]

/-- The native cursor counts exactly the preceding accepted off-diagonal bit intervals. -/
theorem before_cursor (m : Memory w) (k : ℕ) (hk : k ≤ singlePairTrials n d) :
    (D.before m k).1 = D.crossing+(trialPrefix D.trialWords k).length := by
  induction k with
  | zero => simp [before,trialPrefix]
  | succ k ih =>
    let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
    have tv : t.val = k := rfl
    have prev := ih (by omega)
    rw [trialPrefix_step _ t]
    by_cases ok : D.selected t
    · rw [D.before_visit m t ok]
      by_cases eq : D.left=D.right
      · have skip : ¬ (D.selected t ∧ D.left ≠ D.right) := fun h => h.2 eq
        simp only [crossWords,ite_eq_left eq,trialWords,ite_eq_right skip,List.append_nil,Nat.add_zero,tv,prev]
      · have go : D.selected t ∧ D.left ≠ D.right := ⟨ok,eq⟩
        simp only [crossWords,ite_eq_right eq,trialWords,ite_eq_left go,List.length_append,bits,List.length_ofFn,tv,prev,Nat.add_assoc]
    · rw [D.before_skip m t ok]
      simpa only [trialWords,ok,false_and,ite_false,List.append_nil] using prev

/-- At the row boundary the cursor has consumed the complete ordered singleton list. -/
theorem final_cursor (m : Memory w) : (D.before m (singlePairTrials n d)).1 = D.crossing+D.crossingWords.length := by
  simpa only [trialPrefix_full,all_words] using D.before_cursor m _ le_rfl

private theorem single_streams (same : Bool) (bs : List Bool) :
    (singlePositions same bs).filterMap Position.selectorBit = [] ∧
      (singlePositions same bs).filterMap Position.crossBit = if same then [] else bs := by
  cases same <;> induction bs with
    | nil => simp [singlePositions]
    | cons x xs ih => simp_all [singlePositions,List.filterMap_cons,Position.selectorBit,Position.crossBit]

/-- An ordered shared interval and separated singleton banks prepare all native
trials. The diagonal needs only destination separation because its bits are private. -/
theorem preparedRow_of_streams (src : Set ℕ) (m : Memory w) (stream : Resident src m D.crossing D.crossingWords)
    (dest : ∀ (t : Fin (singlePairTrials n d)), D.selected t → ∀ j < blocks*width,
      D.address t+j ∉ src ∧ D.address t+j < 2^w) : D.PreparedRow src m := by
  rw [← D.all_words] at stream
  intro t ok
  let c : Cursor := ⟨D.selector,(D.before m t.val).1,D.address t⟩
  have ss := single_streams (decide (D.left=D.right)) (D.bits t)
  have sel : Resident src m c.selector ((D.positions t).filterMap Position.selectorBit) :=
    ss.1 ▸ Resident.nil src m c.selector
  have eq : (D.positions t).filterMap Position.crossBit = D.trialWords t := by
    rw [positions,ss.2]
    by_cases he : D.left=D.right <;> simp [trialWords,he,ok]
  have cr : Resident src m c.crossing ((D.positions t).filterMap Position.crossBit) := by
    change Resident src m (D.before m t.val).1 _
    rw [eq,D.before_cursor m t.val t.isLt.le]
    exact Resident.atTrial D.trialWords t stream
  exact prepared_of_streams src (D.positions t) c m sel.bits cr.bits sel.addresses cr.addresses
    (fun j hj => dest t ok j (by simpa only [positions,singlePositions,List.length_map,bits,List.length_ofFn] using hj))

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterRawCopy
section
/-! # Copying and validating arbitrary received selector digits

The native selector-copy program needs the delivered binary words and the
two disjoint address ranges. Whether they encode an available selector is
decided only by the subsequent reader's actual rank guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {w n K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Raw copied selector digits, before any selector tuple has been decoded. -/
def rawImage (bs : List Bool) (base : ℕ) (m : Memory w) := image (bs.map Position.selector) base m

private theorem selectorFields (bs : List Bool) :
    (bs.map Position.selector).filterMap Position.selectorBit = bs ∧
    (bs.map Position.selector).filterMap Position.crossBit = [] := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons bit bs ih => simp only [List.map_cons,List.filterMap_cons,Position.selectorBit,Position.crossBit,ih.1,ih.2,and_self]

/-- Copy any delivered selector word to its reserved prefix. The following
reader may still reject it as an out-of-range selector. -/
theorem rawCopy_run (src : Set ℕ) (c : Cursor) (bs : List Bool) (len : bs.length = selectorWidth n K h)
    (r : Bank w) (m : Memory w) (sel : r 36 = word w c.selector) (cross : r 37 = word w c.crossing)
    (base : r 24 = word w c.dest) (input : Resident src m c.selector bs)
    (dest : ∀ j < bs.length, c.dest+j ∉ src ∧ c.dest+j < 2^w) :
    ∃ t es, Runs pub mac (copySelectors n K h) r m es t (rawImage bs c.dest m) ∧
      (Cursor.mk (c.selector+bs.length) c.crossing (c.dest+bs.length)).loaded t ∧
      ∀ j : Reg, j ∉ ([36,37,38,59,60] : List Reg) → t j = r j := by
  let ps := bs.map Position.selector
  obtain ⟨ls,cs⟩ := selectorFields bs
  have ready : Prepared src ps c m := prepared_of_streams src ps c m (ls ▸ input.bits)
    (cs ▸ (Resident.nil src m c.crossing).bits) (ls ▸ input.addresses)
    (cs ▸ (Resident.nil src m c.crossing).addresses) (fun j hj => dest j (by simpa only [ps,List.length_map] using hj))
  let pre := effect false r m startPacket
  have head := effect_runs pub mac false r m startPacket (by decide)
  have hc : c.loaded pre.bank := by
    simp (config := {decide := true}) [pre,startPacket,Code.block,effect,Cursor.loaded,Function.update,sel,cross,base]
    rfl
  let ds := ps.map Position.digit
  let tail := result ds pre.bank m
  have loop := program_run pub mac ds pre.bank m
  have modes : ds.map Digit.mode = List.replicate (selectorWidth n K h) .selector := by
    simp [ds,ps,List.map_map,Function.comp_def,Position.digit,Digit.mode,len,List.map_const']
  rw [modes] at loop
  obtain ⟨loaded,mem,keep⟩ := result_image src ps c pre.bank m hc ready
  have cur : advance ps c = ⟨c.selector+bs.length,c.crossing,c.dest+bs.length⟩ := by
    rw [advance_counts,ls,cs,List.length_nil,Nat.add_zero,List.length_map]
  have hmem : tail.mem = rawImage bs c.dest m := mem
  have execution : Runs pub mac (copySelectors n K h) r m (pre.trace++tail.trace) tail.bank tail.mem := head.seq loop
  exact ⟨tail.bank,pre.trace++tail.trace,hmem ▸ execution,cur ▸ loaded,fun j hj => by
    simp at hj
    exact (keep j (by simp [hj])).trans (by simp [pre,startPacket,Code.block,effect,Function.update,hj])⟩

/-- Every word at the copy destination equals the corresponding original raw bit. -/
theorem rawImage_bits (bs : List Bool) (base : ℕ) (m : Memory w) : BitsAt (rawImage bs base m) base bs := by
  intro j
  apply image_at (bs.map Position.selector) base m ⟨j.val,by simp⟩
  simp [Position.value]

/-- Successful decoding of a copied raw word recovers an actual physical selector whose
canonical source spelling is exactly the original list. -/
theorem rawImage_selector {bs : List Bool} {m : Memory w} {base : ℕ} (len : bs.length = selectorWidth n K h)
    (one : 1 < 2^w) (valid : SelectorRead.Valid (readings (rawImage bs base m)) base (selectorWidth n K h)
      (Fintype.card (Selector n K h))) :
    ∃ u : Selector n K h, bs = selectorStream u ∧ SelectorRead.Stored (readings (rawImage bs base m)) base u := by
  obtain ⟨u,stored,_⟩ := (SelectorRead.valid_iff_existsUnique ..).mp valid
  refine ⟨u,List.ext_getElem (len.trans (selectorStream_length u).symm) ?_,stored⟩
  intro j hj hj'
  let k : Fin (selectorWidth n K h) := ⟨j,len ▸ hj⟩
  have raw := congrArg Fin.val (rawImage_bits bs base m ⟨j,hj⟩)
  change (rawImage bs base m (base+j)).val = (word w bs[j].toNat).val at raw
  rw [word_val _ _ (bs[j].toNat_le.trans_lt one)] at raw
  have eqn := raw.symm.trans (stored k)
  have bit : (selectorStream u)[j] = VPVNP.RAMSerialization.wordBits _
      ⟨(selectorOrder n K h u).val,(selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ k := by
    simp [selectorStream,k]
  rw [bit]
  exact (by decide : ∀ a b : Bool, a.toNat = b.toNat → a = b) _ _ eqn

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterRawPacket
section
/-! # A returning packet validates its raw selector independently of the crossing data -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA RoutingISA.OwnedVertex Physical Physical.VertexIndex VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem body_noSelector (u : Selector n K h) (i : Fin (n+1)) (owner : Bool) :
    Mode.selector ∉ bodyModes b s u i owner := by
  intro member
  obtain ⟨pos,mem,eqn⟩ := List.mem_map.mp member
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp mem
  change (ownedPosition u i owner (fun _ _ => false) (fun _ _ => false) ((bodyOrder n b h s).symm k)).digit.mode = .selector at eqn
  generalize hc : (bodyOrder n b h s).symm k = slot at eqn
  cases slot with
  | inl q => rcases q with ⟨e,j⟩; simp only [ownedPosition] at eqn; split_ifs at eqn <;> cases eqn
  | inr q => rcases q with ⟨e,j⟩; simp only [ownedPosition] at eqn; split_ifs at eqn <;> cases eqn

private theorem decodeOwner_valid (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (r : Bank w) (m : Memory w) (base : ℕ) (owner : OwnerInput (K := K) (h := h) p i high r)
    (addr : readings r 24 = base) (two : 2 < 2^w) (room : base+selectorWidth n K h ≤ 2^w)
    {es t mt} (run : Runs pub mac decodeOwner r m es t mt) :
    SelectorRead.Valid (readings m) base (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
  obtain ⟨y,my,_,_,_,setup,rest⟩ := Runs.seq_iff.mp run
  obtain ⟨_,_,_,_,_,read,_⟩ := Runs.seq_iff.mp rest
  have prim := effect_runs pub mac false r m selectorShape (by decide)
  obtain ⟨_,eqR,eqM⟩ := setup.unique_of_deterministic (by decide) prim
  subst y
  subst my
  have count : Fintype.card (Selector n K h) ≤ 2^w := owner.count.symm.le.trans (r 9).isLt.le
  have fit := Nat.clog_le_of_le_pow count
  let first := effect false r m selectorShape
  have p24 : readings first.bank 24 = base := addr
  have p41 : readings first.bank 41 = selectorWidth n K h := owner.bits
  have p42 : readings first.bank 42 = Fintype.card (Selector n K h) := owner.count
  exact ((SelectorRead.reader_run first.bank m base _ _ p24 p41 p42 two fit room).sound read).1

/-- Every return of the complete packet callback accepts the actual raw
selector chunk, advances exactly that selector cursor, and stores the recovered
selector rank. The body may copy arbitrary words from any crossing pointer. -/
theorem rawPacket_return (src : Set ℕ) (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (bs : List Bool) (len : bs.length = selectorWidth n K h) (sel base : ℕ)
    (r : Bank w) (m : Memory w) (owner : OwnerInput (K := K) (h := h) p i high r)
    (rsel : r 36 = word w sel) (addr : readings r 24 = base)
    (keys : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : base+bankWidth n b h K s ≤ 2^w) (input : Resident src m sel bs)
    (off : ∀ j < bs.length, base+j ∉ src) {es t mt}
    (run : Runs pub mac (ownedPacket n b h K s) r m es t mt) :
    ∃ u : Selector n K h, bs = selectorStream u ∧ SelectorRead.Stored (readings mt) base u ∧
      t 36 = word w (sel+selectorWidth n K h) ∧ (∀ j : Reg, j.val < 36 → t j = r j) ∧
      ∀ x, x < base ∨ base+bankWidth n b h K s ≤ x → mt x = m x := by
  have span : selectorWidth n K h+bodyWidth n b h s = bankWidth n b h K s := by
    simp only [bodyWidth,bankWidth,supplyBase,Nat.add_assoc]
  have prefixRoom : base+selectorWidth n K h ≤ 2^w := by omega
  have one := (Nat.one_le_pow (n+1) 2 (by decide)).trans_lt ((le_max_right ..).trans_lt keys)
  have two : 2 < 2^w := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ n+1)).trans_lt
    ((le_max_right ..).trans_lt keys)
  let c : Cursor := ⟨sel,(r 37).val,base⟩
  obtain ⟨a,fs,copied,hcursor,low⟩ := rawCopy_run (pub := pub) (mac := mac) src c bs len r m rsel
    (Fin.ext (word_val _ _ (r 37).isLt).symm)
    (Fin.ext (addr.trans (word_val _ _ (addr ▸ (r 24).isLt)).symm))
    input (fun j hj => ⟨off j hj,by change base+j < _; omega⟩)
  let img := rawImage bs base m
  obtain ⟨y,my,_,_,_,head,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨v,mv,_,_,_,copy,decode⟩ := Runs.seq_iff.mp head
  have det : (copySelectors n K h).deterministic = true := (Bool.and_eq_true_iff.mp ownedPrefix_deterministic).1
  obtain ⟨_,eqR,eqM⟩ := copy.unique_of_deterministic det copied
  subst v
  subst mv
  have stable (j : Reg) (hj : j.val < 36) : a j = r j :=
    low j ((by decide : ∀ j : Reg, j.val < 36 → j ∉ ([36,37,38,59,60] : List Reg)) j hj)
  have en : OwnerInput (K := K) (h := h) p i high a := by
    obtain ⟨hu,ho,hg,hi,hn,hb,hk⟩ := owner
    constructor <;> apply Eq.trans (congrArg Fin.val (stable _ (by decide))) <;> assumption
  have a24 := (congrArg Fin.val (stable 24 (by decide))).trans addr
  have valid := decodeOwner_valid p i high a img base en a24 two prefixRoom decode
  obtain ⟨u,spelled,stored⟩ := rawImage_selector len one valid
  obtain ⟨z,gs,canonical,_,_,key,place,side,keep⟩ := decodeOwner_run (pub := pub) (mac := mac)
    p i high u a img base en a24 stored keys prefixRoom
  obtain ⟨_,eqR,eqM⟩ := decode.unique_of_deterministic (by decide) canonical
  subst y
  subst my
  have preserved (j : Reg) (hj : j.val < 39 ∨ j=59) :=
    keep j ((by decide : ∀ j : Reg, j.val < 39 ∨ j=59 → j ∉ decodeScratch) j hj)
  have d1 := (preserved 59 (by decide)).trans hcursor.2.2.2
  obtain ⟨ds,modes,_,endReg,endMem⟩ := (scatterPacket_iff u i (ownerBit i p.1.2 high) z img d1 key place side keys).mp tail
  let init := Function.update z (58 : Reg) 0
  have count : ds.length = bodyWidth n b h s := by
    simpa only [bodyModes,bodyPositions,List.length_map,List.length_ofFn] using congrArg List.length modes
  have frame := result_frame ds init img (base+bs.length) d1
    ((preserved 38 (by decide)).trans hcursor.2.2.1) (by omega)
  have none := modes ▸ body_noSelector (b := b) (s := s) u i (ownerBit i p.1.2 high)
  refine ⟨u,spelled,?_,?_,?_,?_⟩
  · intro j
    have hbefore : base+j.val < base+bs.length := by rw [len]; exact Nat.add_lt_add_left j.isLt _
    exact (congrArg Fin.val ((congrFun endMem _).trans (frame.2.2.1 _ (.inl hbefore)))).trans (stored j)
  · rw [endReg,frame.2.2.2 none]
    exact len ▸ (preserved 36 (by decide)).trans hcursor.1
  · intro j hj
    have held := (by decide : ∀ j : Reg, j.val < 36 → j ∉ ([36,37,38,60] : List Reg) ∧ j ≠ 58) j hj
    exact (congrFun endReg j).trans ((frame.2.1 j held.1).trans
      ((Function.update_of_ne held.2 ..).trans ((preserved j (.inl (by omega))).trans (stable j hj))))
  · intro x hx
    apply (congrFun endMem x).trans
    apply (frame.2.2.1 x (by omega)).trans
    apply image_outside
    rw [List.length_map]
    omega

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamPrivateKeysTrials
section
/-! # Private choices in the order of the native packet and singleton trials

Each accepted packet contributes the choices from its body slots. An accepted
singleton contributes its bits when the two symbols at the grouping coordinate
coincide. Rejected trials contribute the empty list to both native scans.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned RoutingISA.Owned

/-- The packet row consumes the private digits of each visited body in trial order. -/
theorem PacketRowData.rowChoices_eq_visits {n d blocks b h K s : ℕ}
    (D : PacketRowData n d blocks b h K s) :
    rowChoices packetTrialValid D.choices = (packetVisits blocks D.axis D.pair).flatMap
      fun p => ((D.body p).map Position.digit).flatMap Digit.choices := by
  rw [← D.all_words, rowChoices, List.ofFn_eq_map, ← List.flatMap_def]
  apply List.flatMap_congr
  intro t _
  by_cases ok : packetTrialValid t <;>
    simp [PacketRowData.choices, PacketRowData.trialWords, packetTrial, ok, PacketRowData.packet]

/-- A diagonal row consumes every visited singleton bit in slot order. A strict
row reads its singleton bits from the shared stream and consumes no private choices. -/
theorem SingleRowData.rowChoices_eq_visits {n d blocks width : ℕ}
    (D : SingleRowData n d (blocks * width)) :
    rowChoices D.selected D.localBits = if D.left = D.right then
      (singleVisits blocks width D.axis D.left D.right).map D.slotBit else [] := by
  by_cases diag : D.left = D.right
  · rw [ite_eq_left diag, singleVisits, List.map_flatMap, rowChoices, List.ofFn_eq_map,
      ← List.flatMap_def]
    apply List.flatMap_congr
    intro t _
    rw [D.localBits_eq, ite_eq_left diag, D.candidate_bits]
  · simp [rowChoices, D.localBits_eq, diag]

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterSharedStreams
section
/-! # Canonical common words of each strict label-pair view

Both incident groups read the same selector stream. Its crossing suffix consists
of packet bits in the stable packet-counter order, then singleton bits in the two
orientations. These lists realize the exact widths of the declaration at its chosen cut.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned VPVNP.MotifBase Tally

variable {n d blocks b h K s : ℕ}

/-- The selector prefix of one actual strict symbol-pair row. -/
def commonSelectors (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) : List Bool :=
  (packetVisits blocks i sym).flatMap (selectorStream ∘ select)

/-- The stable crossing suffix of one actual strict row. It visits both singleton orientations once. -/
def commonCrossings (b : ℕ) (i : Fin (n+1)) (sym : Symbols d)
    (select : Packet n d blocks → Selector n K h)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) : List Bool :=
  (packetVisits blocks i sym).flatMap (fun p => crossingStream b (select p) i (z p)) ++
    (singleVisits blocks (h*b) i sym.val.1 sym.val.2).map single ++
    (singleVisits blocks (h*b) i sym.val.2 sym.val.1).map single

/-- The public row descriptor reserves exactly the emitted little-endian selector words. -/
theorem commonSelectors_length (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    (commonSelectors select i sym).length = rowSelectorBits n d blocks K h i (Sym2.mk sym.val.1 sym.val.2) := by
  simp only [commonSelectors,List.length_flatMap,Function.comp_def,selectorStream_length]
  rw [packetVisits_sum,strict_rowSelectorBits]
  simp [card_packets_row,selectorWidth,VPVNP.MotifWidths.selectorBits,Selector]

private theorem single_ones {n d blocks b h K s : ℕ} (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (a t : Fin d) (neq : a ≠ t) :
    ((singleVisits blocks (h*b) i a t).map fun q => crossCount b s select (.inr q) i).sum =
      (singleVisits blocks (h*b) i a t).length := by
  have fixed : (singleVisits blocks (h*b) i a t).map (fun q => crossCount b s select (.inr q) i) =
      (singleVisits blocks (h*b) i a t).map (fun _ => (1 : ℕ)) := by
    apply List.map_congr_left
    intro q hq
    obtain ⟨ha,ht⟩ := (mem_singleVisits _ _ _ _ _ q).mp hq
    simp [crossCount,ha,ht,neq]
  rw [fixed]
  simp

/-- The shared bit list after the selector prefix has exactly the declared cut width. -/
theorem commonCrossings_length (i : Fin (n+1)) (sym : Symbols d)
    (select : Packet n d blocks → Selector n K h)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) :
    (commonCrossings b i sym select z single).length =
      subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i := by
  rw [← strictVisits_subtotal b s select i i sym,single_ones select i _ _ sym.property.ne,
    single_ones select i _ _ sym.property.ne']
  simp only [commonCrossings,List.length_append,List.length_map,List.length_flatMap,
    crossingStream_length,crossCount]

/-- If the binary declaration passes, its actual reserved selector-plus-crossing
length is exactly the number of words produced in canonical order. -/
theorem strictShared_length (sym : Symbols d)
    (select : Packet n d blocks → Selector n K h)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) (D : LengthDeclaration n d)
    (valid : passesLengths b s select D) :
    (commonSelectors select D.1 sym ++ commonCrossings b D.1 sym select z single).length =
      rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)+D.2 (Sym2.mk sym.val.1 sym.val.2) D.1 := by
  rw [List.length_append,commonSelectors_length,commonCrossings_length,valid.1]

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterCommonPrepared
section
/-! # Three physical scatter passes on the actual delivered strict-row words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- The ordered singleton pass starts at the cursors returned by its predecessor. -/
def singletonRow (a t : Fin d) (bank sel cross : ℕ)
    (value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool) : SingleRowData n d (blocks*(h*b)) :=
  ⟨D.axis,a,t,bank,sel,cross,value⟩

/-- Starting with the actual two common words of a strict row, the packet pass
and both singleton orientations meet their native preparation conditions in their
own successive memories. The final crossing cursor reaches the declared suffix
end and the original protected words survive all three passes. -/
theorem strictRows_prepared (src : Set ℕ) (m : Memory w) (bank : ℕ)
    (value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool)
    (sels : Resident src m D.selector (commonSelectors D.select D.axis D.pair))
    (cross : Resident src m D.crossing (commonCrossings b D.axis D.pair D.select D.supply (fun z => value z.1.val z.2)))
    (packetDest : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ j < bankWidth n b h K s,
      OwnedVertex.bankAt D.base D.stride p+j ∉ src ∧ OwnedVertex.bankAt D.base D.stride p+j < 2^w)
    (singleDest : ∀ u v : Label (n+1) d, ∀ j < blocks*(h*b),
      let addr := singleBase bank (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j
      addr ∉ src ∧ addr < 2^w) :
    let endP := D.before m (packetTrials n d blocks)
    let first := D.singletonRow D.pair.val.1 D.pair.val.2 bank endP.sel endP.cross value
    let endA := first.before endP.mem (singlePairTrials n d)
    let second := D.singletonRow D.pair.val.2 D.pair.val.1 bank endP.sel endA.1 value
    let endB := second.before endA.2 (singlePairTrials n d)
    D.PreparedRow src m ∧ first.PreparedRow src endP.mem ∧ second.PreparedRow src endA.2 ∧
      endB.1 = D.crossing+(commonCrossings b D.axis D.pair D.select D.supply (fun z => value z.1.val z.2)).length ∧
      ∀ j ∈ src, endB.2 j = m j := by
  intro endP first endA second endB
  let ps := (packetVisits blocks D.axis D.pair).flatMap (fun p => crossingStream b (D.select p) D.axis (D.supply p))
  let lo := (singleVisits blocks (h*b) D.axis D.pair.val.1 D.pair.val.2).map (fun z => value z.1.val z.2)
  let hi := (singleVisits blocks (h*b) D.axis D.pair.val.2 D.pair.val.1).map (fun z => value z.1.val z.2)
  change Resident src m D.crossing (ps++lo++hi) at cross
  have pstream : Resident src m D.crossing ps := by
    simpa only [List.length_nil,Nat.add_zero] using Resident.slice [] ps (lo++hi)
      (by simpa only [List.nil_append,List.append_assoc] using cross : Resident src m D.crossing ([]++ps++(lo++hi)))
  have prepP := D.preparedRow_of_streams src m sels pstream packetDest
  have sourceP : ∀ j ∈ src, endP.mem j = m j := D.before_source m prepP _
  have cursorP : endP.cross = D.crossing+ps.length := (D.final_cursors m).2
  have firstWords : first.crossingWords = lo := ite_eq_right D.pair.property.ne
  have firstRead : Resident src endP.mem first.crossing first.crossingWords := by
    change Resident src endP.mem endP.cross first.crossingWords
    rw [cursorP,firstWords]
    exact (Resident.slice ps lo hi cross).congr sourceP
  have prepA := first.preparedRow_of_streams src endP.mem firstRead (fun t _ => singleDest (first.pair t).1 (first.pair t).2)
  have sourceA : ∀ j ∈ src, endA.2 j = m j := fun j hj => (first.before_source endP.mem prepA _ j hj).trans (sourceP j hj)
  have cursorA : endA.1 = D.crossing+ps.length+lo.length := by
    rw [show endA.1 = endP.cross+first.crossingWords.length from first.final_cursor endP.mem,cursorP,firstWords]
  have secondWords : second.crossingWords = hi := ite_eq_right D.pair.property.ne'
  have secondRead : Resident src endA.2 second.crossing second.crossingWords := by
    change Resident src endA.2 endA.1 second.crossingWords
    rw [cursorA,secondWords]
    have bits := Resident.slice (ps++lo) hi [] (by simpa only [List.append_nil] using cross : Resident src m D.crossing ((ps++lo)++hi++[]))
    simpa only [List.length_append,Nat.add_assoc] using bits.congr sourceA
  have prepB := second.preparedRow_of_streams src endA.2 secondRead (fun t _ => singleDest (second.pair t).1 (second.pair t).2)
  refine ⟨prepP,prepA,prepB,?_,fun j hj => (second.before_source endA.2 prepB _ j hj).trans (sourceA j hj)⟩
  change endB.1 = D.crossing+(ps++lo++hi).length
  rw [show endB.1 = endA.1+second.crossingWords.length from second.final_cursor endA.2,cursorA,secondWords]
  simp only [List.length_append,Nat.add_assoc]

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterRowCrossKeys
section
/-! # Every raw crossing word decodes to one valuation of its strict row

The order starts with native packet trials and their active cut lanes, then
continues with the two directed singleton scans. Each physical shared bit of
the row occurs once in this list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned VPVNP.MotifBase

variable {n d blocks h K : ℕ}

/-- A physical shared bit on this strict row, either a cut lane in its selected
packet or one singleton bit from the unordered row. -/
abbrev RowCrossBit (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :=
  (Σ p : {p : Packet n d blocks // p.1.1 i = sym}, CrossLane (select p.val) i s) ⊕
    {z : SingleSlot n d blocks (h*b) // itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk sym.val.1 sym.val.2}

private def rowPackets (blocks : ℕ) (i : Fin (n+1)) (sym : Symbols d) :=
  (packetVisits blocks i sym).attachWith (fun p => p.1.1 i = sym) (fun p hp => (mem_packetVisits blocks i sym p).mp hp)

private def rowSingles (blocks width : ℕ) (i : Fin (n+1)) (sym : Symbols d) :=
  (singleVisits blocks width i sym.val.1 sym.val.2 ++ singleVisits blocks width i sym.val.2 sym.val.1).attachWith
    (fun z => itemRow i (.inr z : Item n d blocks width) = Sym2.mk sym.val.1 sym.val.2)
    (fun z hz => (mem_singleVisits_append blocks width i sym.val.1 sym.val.2 z).mp hz)

/-- All row keys in their actual raw suffix order. -/
def rowCrossKeys (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    List (RowCrossBit b s select i sym) :=
  ((rowPackets blocks i sym).sigma (fun p => crossKeys b (select p.val) i s)).map Sum.inl ++
    (rowSingles blocks (h*b) i sym).map Sum.inr

/-- Every physical key of the strict row occurs in its emitted list. -/
theorem rowCrossKeys_mem (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d)
    (x : RowCrossBit b s select i sym) : x ∈ rowCrossKeys b s select i sym := by
  rw [rowCrossKeys,List.mem_append]
  cases x with
  | inl q =>
    obtain ⟨p,k⟩ := q
    apply Or.inl
    refine List.mem_map.mpr ⟨⟨p,k⟩,List.mem_sigma.mpr ⟨?_,crossKeys_mem b (select p.val) i k⟩,rfl⟩
    exact (List.mem_attachWith _ p).mpr ((mem_packetVisits blocks i sym p.val).mpr p.property)
  | inr z =>
    apply Or.inr (List.mem_map.mpr ⟨z,?_,rfl⟩)
    exact (List.mem_attachWith _ z).mpr ((mem_singleVisits_append blocks (h*b) i _ _ z.val).mpr z.property)

/-- No two raw suffix offsets refer to the same physical row bit. -/
theorem rowCrossKeys_nodup (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    (rowCrossKeys b s select i sym).Nodup := by
  have hp : (rowPackets blocks i sym).Nodup := List.Nodup.of_map Subtype.val
    (by simpa only [rowPackets,List.attachWith_map_subtype_val] using packetVisits_nodup blocks i sym)
  have hs : (rowSingles blocks (h*b) i sym).Nodup := List.Nodup.of_map Subtype.val
    (by simpa only [rowSingles,List.attachWith_map_subtype_val] using singleVisits_append_nodup blocks (h*b) i _ _ sym.property.ne)
  refine List.nodup_append.mpr ⟨(hp.sigma (fun _ => crossKeys_nodup ..)).map Sum.inl_injective,
    hs.map Sum.inr_injective,?_⟩
  intro x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact Sum.inl_ne_inr

/-- The physical value of one shared row bit. -/
def rowCrossValue {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d}
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) : RowCrossBit b s select i sym → Bool
  | .inl ⟨p,k⟩ => z p.val (k.1,i) k.2
  | .inr x => single x.val

/-- Encoding the physical valuation gives exactly the native packet and
singleton crossing stream, bit for bit. -/
theorem commonCrossings_eq_keys (b : ℕ) (i : Fin (n+1)) (sym : Symbols d) (select : Packet n d blocks → Selector n K h)
    {s : ℕ} (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) :
    commonCrossings b i sym select z single = (rowCrossKeys b s select i sym).map (rowCrossValue z single) := by
  rw [rowCrossKeys,List.map_append,List.map_map,List.map_map,commonCrossings,List.append_assoc]
  congr 1
  · rw [List.sigma,List.map_flatMap]
    let f := fun p : Packet n d blocks => crossingStream b (select p) i (z p)
    change (packetVisits blocks i sym).flatMap f = _
    rw [← (List.attachWith_map_subtype_val (fun p hp => (mem_packetVisits blocks i sym p).mp hp)),List.flatMap_map]
    apply List.flatMap_congr
    intro p _
    simp only [f,List.map_map,crossingStream_eq_keys]
    rfl
  · change _ = (rowSingles blocks (h*b) i sym).map (fun x => single x.val)
    rw [rowSingles,List.attachWith_map_val,List.map_append]

/-- The number of raw key positions is exactly the declared row width at its grouping cut. -/
theorem rowCrossKeys_length (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    (rowCrossKeys b s select i sym).length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i := by
  have eq := commonCrossings_length (b := b) (s := s) i sym select (fun _ _ _ => false) (fun _ => false)
  rwa [commonCrossings_eq_keys,List.length_map] at eq

/-- Bijection between valuations on exactly the physical shared bits of this
row and arbitrary raw suffixes of the declared length. -/
noncomputable def rowCrossEquiv (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    (RowCrossBit b s select i sym → Bool) ≃
      {xs : List Bool // xs.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i} := by
  classical
  let ks := rowCrossKeys b s select i sym
  let ord := List.Nodup.getEquivOfForallMemList ks (rowCrossKeys_nodup ..) (rowCrossKeys_mem b s select i sym)
  have len := rowCrossKeys_length b s select i sym
  refine ⟨fun f => ⟨ks.map f,by simpa only [List.length_map] using len⟩,
    fun xs q => xs.val[(ord.symm q).val]'(by rw [xs.property,← len]; exact (ord.symm q).isLt),?_,?_⟩
  · intro f
    funext q
    simp only [List.getElem_map]
    exact congrArg f (ord.apply_symm_apply q)
  · intro xs
    apply Subtype.ext
    apply List.ext_getElem (by simpa only [List.length_map] using len.trans xs.property.symm)
    intro j hj _
    have hlt : j < ks.length := by simpa using hj
    have eq : ord.symm (ks[j]) = ⟨j,hlt⟩ := ord.symm_apply_apply ⟨j,hlt⟩
    simp [eq]

/-- Encoding the row valuation recovers the native common suffix. -/
theorem rowCrossEquiv_encode (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) :
    ((rowCrossEquiv b s select i sym) (rowCrossValue z single)).val = commonCrossings b i sym select z single :=
  (commonCrossings_eq_keys ..).symm

/-- Supply digits recovered from a row valuation on its active cut. Other
positions receive a fixed zero extension. -/
def rowSupply {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d}
    (f : RowCrossBit b s select i sym → Bool) (p : Packet n d blocks) (e : Edge (n+1))
    (j : Fin (payload (onEdge s) (select p).2 e)) : Bool :=
  if hp : p.1.1 i = sym then
    if he : e.2 = i then f (.inl ⟨⟨p,hp⟩,e.1,⟨j.val,by simpa only [← he] using j.isLt⟩⟩) else false
  else false

/-- Singleton digits recovered from this unordered row. -/
def rowSingleton {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d}
    (f : RowCrossBit b s select i sym → Bool) (z : SingleSlot n d blocks (h*b)) : Bool :=
  if hz : itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk sym.val.1 sym.val.2 then f (.inr ⟨z,hz⟩) else false

/-- The two concrete arrays recovered from the row valuation restrict to that
same valuation at every physical key. -/
theorem rowCrossValue_extend {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d}
    (f : RowCrossBit b s select i sym → Bool) : rowCrossValue (rowSupply f) (rowSingleton f) = f := by
  funext x
  cases x with
  | inl q => rcases q with ⟨p,v,j⟩; simp only [rowCrossValue,rowSupply,dite_eq_left p.property,dite_true]
  | inr z => simp only [rowCrossValue,rowSingleton,dite_eq_left z.property]

/-- Decoding a raw suffix and populating the physical arrays produces those
exact raw bits again in the native trial order. -/
theorem commonCrossings_decode (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d)
    (raw : {xs : List Bool // xs.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i}) :
    let f := (rowCrossEquiv b s select i sym).symm raw
    commonCrossings b i sym select (rowSupply f) (rowSingleton f) = raw.val := by
  intro f
  rw [commonCrossings_eq_keys,rowCrossValue_extend]
  exact congrArg Subtype.val ((rowCrossEquiv b s select i sym).apply_symm_apply raw)

/-- Each arbitrary word of the declared length encodes precisely one assignment
on the physical shared row bits. -/
theorem existsUnique_rowCrossValue (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d)
    (raw : List Bool) (len : raw.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i) :
    ∃! f : RowCrossBit b s select i sym → Bool, (rowCrossKeys b s select i sym).map f = raw := by
  let e := rowCrossEquiv b s select i sym
  let x : {xs : List Bool // xs.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i} := ⟨raw,len⟩
  exact ⟨e.symm x,congrArg Subtype.val (e.apply_symm_apply x),fun f hf => e.injective ((Subtype.ext hf).trans (e.apply_symm_apply x).symm)⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end
