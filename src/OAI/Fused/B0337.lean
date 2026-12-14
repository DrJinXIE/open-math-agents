-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0322x3
import OAI.Fused.B0233x2
import OAI.Computability.BorderVNP.CubeISALocalRowFinish
import OAI.Fused.B0323x1

-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPacketRowInverse
section
/-! # Inverting every returning native packet row into physical bit assignments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

private theorem program_native (ms : List Mode) : (program ms).nativeOnly = true := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    exact Bool.and_eq_true_iff.mpr ⟨by cases m <;> decide,ih⟩

/-- The complete packet scan and its dispatch table contain only native instructions. -/
theorem loop_nativeOnly (n b h K s : ℕ) :
    (rowLoop (packetCandidate n) (ownedPacket n b h K s)).nativeOnly = true := by
  have prepare := (packetCandidate n).nativeOnly_of_unsigned (packetCandidate_frame n).1
  have first : (ownedPrefix n K h).nativeOnly = true := by
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨by decide,program_native _⟩,decodeOwner.nativeOnly_of_unsigned (by decide)⟩
  have tail : (scatterPacket n b h K s).nativeOnly = true := dispatch_nativeOnly _ (fun _ _ _ => program_native _)
  simp only [rowLoop,ownedPacket,Code.nativeOnly,prepare,first,tail,Bool.and_self]

/-- All fetched PCs in the complete native packet row carry the native opcode tag. -/
theorem native_tags (n b h K s : ℕ) :
    ∀ pc, (rowLoop (packetCandidate n) (ownedPacket n b h K s)).program.tag pc = .native :=
  Code.program_tag_native _ (loop_nativeOnly n b h K s)

/-- Every actual native return of this entire row recovers physical private assignments, with
the complete trace, sign, cost and final memory of that realization. All original crossing and
non-owned data agree. Two returns on the same chronological word agree in their full state. -/
theorem recover (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r₀ : Bank w) (m₀ : Memory w) (entry : D.Entry r₀ m₀)
    (prepared : D.PreparedRow src m₀) (positive : 0 < D.stride) (width : selectorWidth n K h ≤ D.stride)
    (allocation : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ 2^w)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    {es t mt} (run : Runs pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) r₀ m₀ es t mt) :
    ∃ x z, D.KeepsExterior x z ∧
      (∀ p, (D.body p).map Position.routed = ((D.withWords x z).body p).map Position.routed) ∧
      TraceOK es (rowChoices packetTrialValid (D.withWords x z).choices) es.length ∧
      traceCost es ≤ (∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then ownedPacketCost n b h K s else 1))+1 ∧
      (D.withWords x z).At r₀ m₀ (packetTrials n d blocks) t mt := by
  let bs := es.flatMap TeamRAM.Event.choices
  obtain ⟨x,z,outside,routed,tape⟩ := D.realize_tape (ChoiceTape.extend bs)
  let E := D.withWords x z
  have start : E.Entry r₀ m₀ := ⟨entry.scan,entry.group,entry.axis,entry.dim,entry.width,entry.count,
    entry.selector,entry.crossing⟩
  obtain ⟨fs,y,my,canon,tr,cost,state⟩ := E.scatterRow_run pub mac src r₀ m₀ start
    (D.prepared_withWords m₀ prepared x z routed) positive width allocation fit
  obtain ⟨a,a',compat⟩ := ChoiceTape.compatible bs (ChoiceTape.offset D.privateWidth (packetTrials n d blocks))
  have agree := (congrArg (· ++ a) (tr.2.1.trans tape)).trans compat
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (native_tags n b h K s) canon run agree
  exact ⟨x,z,outside,routed,tr,cost,state⟩

/-- Equal chronological private choices on two actual returns yield the same whole row path. -/
theorem unique {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r m es t mt fs y my}
    (first : Runs pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) r m es t mt)
    (second : Runs pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) r m fs y my)
    (eqn : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = y ∧ mt = my :=
  unique_returns (native_tags n b h K s) first second (tail := []) (tail' := []) (by simpa using eqn)

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowDiagonal
section
/-! # Verifying the subtotal of a diagonal symbol row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM CubeLengths

/-- The diagonal singleton orientation computes the full physical subtotal. Comparing it
against the preserved claim returns precisely when every coordinate agrees. Every return
restores the vertex cursor and preserves all memory outside the computed row. -/
theorem diagonalTail_run {w n d blocks K h : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (a : Fin d)
    (B s base claim saved : ℕ) (select : Packet n d blocks → Selector n K h)
    (declared : Fin (n+1) → ℕ) (cfg : SingleTally.Config i a a base (blocks*(h*B)) (.ofWords r m))
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w) (dim : n+1 < 2^w)
    (baseFit : base+(n+1) ≤ 2^w)
    (fit : ∀ j : Fin (n+1), subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j < 2^w)
    (clear : ∀ j : Fin (n+1), readings m (base+j.val) = 0)
    (h59 : readings r 59 = claim) (h61 : readings r 61 = saved)
    (claimWords : ∀ j : Fin (n+1), readings m (claim+j.val) = declared j)
    (outside : ∀ j : Fin (n+1), claim+j.val < base ∨ base+(n+1) ≤ claim+j.val)
    (claimFit : claim+(n+1) ≤ 2^w) :
    TestRun pub mac (.seq (SingleTally.oriented n) (.seq finish compare)) r m
      ((4+SingleTally.rowCost i a a (blocks*(h*B)))+(5+((n+1)*(rowBody.slots+1)+1)))
      (∀ j, subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j = declared j)
      (fun z => z.reg 7 = saved ∧ (∀ j : Fin (n+1), z.mem (base+j.val) =
        subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j) ∧
        ∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x) := by
  let count := subtotals itemRow (crossCount B s select) i (Sym2.mk a a)
  obtain ⟨es,t,mt,run,cost,rows,untouched⟩ := DeclaredRow.diagonal_run pub mac r m i a B s base select
    cfg ctr labelFit dim baseFit (fun j => by simpa only [clear,Nat.zero_add] using fit j)
  have tallied : BoundedRun pub mac (SingleTally.oriented n) r m (4+SingleTally.rowCost i a a (blocks*(h*B)))
      (fun z => (∀ j : Fin (n+1), z.mem (base+j.val) = count j) ∧
        (∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x) ∧
        ∀ k : Reg, k ∈ ([0,1,5,9,22,23,59,61] : List Reg) → z.reg k = readings r k) :=
    ⟨es,t,mt,run,cost,fun j => by simpa only [clear,Nat.zero_add,count] using rows j,untouched,
      fun k hk => congrArg Fin.val (run.keepsReg (diagonalTally_keeps n k hk))⟩
  apply ((tallied.asTest (diagonalTally_deterministic n)).seq
    (b := .seq finish compare) (cb := 5+((n+1)*(rowBody.slots+1)+1)) (ob := ∀ j, count j = declared j)
    (Q := fun z => z.reg 7 = saved ∧ (∀ j : Fin (n+1), z.mem (base+j.val) = count j) ∧
      ∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x) ?_).mono le_rfl
    (by simp only [true_and,count]) (fun _ hz => hz)
  rintro u mu ⟨actual,keepMem,regs⟩
  change ∀ j : Fin (n+1), readings mu (base+j.val) = count j at actual
  have claimed (j : Fin (n+1)) : readings mu (claim+j.val) = declared j :=
    (keepMem _ (outside j)).trans (claimWords j)
  apply (finishCompare_run pub mac u mu n base claim saved
    ((regs 0 (by decide)).trans cfg.zero) ((regs 1 (by decide)).trans cfg.one)
    ((regs 5 (by decide)).trans cfg.dim) ((regs 9 (by decide)).trans cfg.row)
    ((regs 59 (by decide)).trans h59) ((regs 61 (by decide)).trans h61) dim baseFit claimFit).mono le_rfl
  · simp only [actual,claimed]
  · rintro z ⟨mem,cursor⟩
    exact ⟨cursor,fun j => (congrFun mem _).trans (actual j),fun x hx => (congrFun mem x).trans (keepMem x hx)⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowStrict
section
/-! # Exact verification of one strict local cube row

Starting with the cleared row and the packet bank's stored selectors, the
three native traversals count the selected packet edges and both orientations
of singleton endpoints. The final comparison reads the preserved declaration
and restores the vertex cursor on every returning path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM CubeLengths

/-- The native strict-row traversal and comparison return exactly for an accurate
declaration. Each returned path has the true subtotal in every coordinate and
preserves all memory outside the row and the decoded selector scratch. -/
theorem strictTail_run {w n d blocks K h : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (sym : Symbols d)
    (B s base scratch bank stride claim saved : ℕ)
    (select : Packet n d blocks → Selector n K h) (declared : Fin (n+1) → ℕ)
    (ready : Owned.packetReady (blocks := blocks) i sym stride bank 0 (.ofWords r m))
    (cfg : SingleTally.Config i sym.val.1 sym.val.2 base (blocks*(h*B)) (.ofWords r m))
    (header : PacketTally.Header (readings m) (readings r 8) n K h base scratch s)
    (room : PacketTally.Rooms w n d blocks K h base scratch (readings r 8) bank stride)
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w) (dim : n+1 < 2^w)
    (packetFit : packetTrials n d blocks*(h*s) < 2^w)
    (stored : ∀ p : {p : Packet n d blocks // p.1.1 i = sym},
      SelectorRead.Stored (readings m) (bank+packetIndex p.val*stride) (select p.val))
    (fit : ∀ j : Fin (n+1), subtotals itemRow (crossCount B s select) i
      (Sym2.mk sym.val.1 sym.val.2) j < 2^w)
    (cleared : ∀ j : Fin (n+1), readings m (base+j.val) = 0)
    (h59 : readings r 59 = claim) (h61 : readings r 61 = saved)
    (claimWords : ∀ j : Fin (n+1), readings m (claim+j.val) = declared j)
    (outside : ∀ j : Fin (n+1), PacketTally.Outside n h base scratch (claim+j.val))
    (claimFit : claim+(n+1) ≤ 2^w) :
    TestRun pub mac (.seq (DeclaredRow.strict n) (.seq SingleTally.swap (.seq finish compare))) r m
      (DeclaredRow.strictCost i sym blocks B K h + (3+(5+((n+1)*(rowBody.slots+1)+1))))
      (∀ j, subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j = declared j)
      (fun z => z.reg 7 = saved ∧
        (∀ j : Fin (n+1), z.mem (base+j.val) =
          subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j) ∧
        ∀ x, PacketTally.Outside n h base scratch x → z.mem x = readings m x) := by
  let count := subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2)
  obtain ⟨es,t,mt,run,cost,rows,untouched⟩ := DeclaredRow.strict_run pub mac r m i sym B s
    base scratch bank stride select ready cfg header room ctr labelFit dim
    (fun j => by simpa only [cleared,Nat.zero_add] using packetFit)
    stored (fun j => by simpa only [cleared,Nat.zero_add] using fit j)
  have tallied : BoundedRun pub mac (DeclaredRow.strict n) r m (DeclaredRow.strictCost i sym blocks B K h)
      (fun z => (∀ j : Fin (n+1), z.mem (base+j.val) = count j) ∧
        (∀ x, PacketTally.Outside n h base scratch x → z.mem x = readings m x) ∧
        ∀ k : Reg, k ∈ ([0,1,5,9,22,23,59,61] : List Reg) → z.reg k = readings r k) :=
    ⟨es,t,mt,run,cost,fun j => by simpa only [cleared,Nat.zero_add,count] using rows j,untouched,
      fun k hk => congrArg Fin.val (run.keepsReg (strictTally_keeps n k hk))⟩
  apply ((tallied.asTest (strictTally_deterministic n)).seq
    (b := .seq SingleTally.swap (.seq finish compare)) (cb := 3+(5+((n+1)*(rowBody.slots+1)+1)))
    (ob := ∀ j, count j = declared j)
    (Q := fun z => z.reg 7 = saved ∧ (∀ j : Fin (n+1), z.mem (base+j.val) = count j) ∧
      ∀ x, PacketTally.Outside n h base scratch x → z.mem x = readings m x) ?_).mono le_rfl
    (by simp only [true_and,count]) (fun _ hz => hz)
  intro t mt ht
  obtain ⟨trueRow,keepMem,regs⟩ := ht
  change ∀ j : Fin (n+1), readings mt (base+j.val) = count j at trueRow
  have claimed (j : Fin (n+1)) : readings mt (claim+j.val) = declared j :=
    (keepMem _ (outside j)).trans (claimWords j)
  apply (swapFinishCompare_run pub mac t mt n base claim saved
    ((regs 0 (by decide)).trans cfg.zero) ((regs 1 (by decide)).trans cfg.one)
    ((regs 5 (by decide)).trans cfg.dim) ((regs 9 (by decide)).trans cfg.row)
    ((regs 59 (by decide)).trans h59) ((regs 61 (by decide)).trans h61) dim room.rowWords claimFit).mono le_rfl
  · simp only [trueRow,claimed]
  · rintro z ⟨hm,cursor⟩
    exact ⟨cursor, fun j => (congrFun hm _).trans (trueRow j),
      fun x hx => (congrFun hm x).trans (keepMem x hx)⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowChecked
section
/-! # Exact native verification of the physical declaration at every owned row

The declaration comes from the parsed common header. The packet selector
fields come from the preceding strict-side assembly. The native role reads
both, resets its subtotal on every incidence, checks each coordinate, and
preserves all shared inputs and outer cursors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally CubeLengths OwnedRowSetup

variable {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- Actual per-strict-role allowance, including the coordinate-row zero fill and comparison. -/
def strictTicks {d : ℕ} (n b h K s blocks : ℕ) (i : Fin (n+1)) (pair : Symbols d) : ℕ :=
  (setup n b h K s).slots+(4*(n+1)+1+
    (DeclaredRow.strictCost i pair blocks b K h+(3+(5+((n+1)*(rowBody.slots+1)+1)))))

/-- Actual per-diagonal-role allowance, including its single scalar orientation. -/
def diagonalTicks {d : ℕ} (n b h K s blocks : ℕ) (i : Fin (n+1)) (a : Fin d) : ℕ :=
  (setup n b h K s).slots+(4*(n+1)+1+
    ((4+SingleTally.rowCost i a a (blocks*(h*b)))+(5+((n+1)*(rowBody.slots+1)+1))))

private theorem claimProtected {l : OwnedRowSetup.Layout} {b h K s frame actual claimed : ℕ}
    (space : Space l w n b h K s frame actual claimed) (lo hi : Fin l.d) (j : Fin (n+1)) :
    Protected n h actual (head l n b h K s) (atPair claimed l.d n lo.val hi.val+j.val) := by
  have lim := row_before_bank space lo hi
  have bank := bank_le_head l n b h K s
  have hi := j.isLt
  exact ⟨(claimOutside space lo _ j).1,.inl (by omega)⟩

/-- A complete strict role accepts precisely its correct coordinate vector, for
the actual packet selector tuple and the decoded public table. No row totals are
assumed in the mutable scratch. -/
theorem strictChecked_run (r : Bank w) (m : Memory w) (l : OwnedRowSetup.Layout) (i : Fin (n+1)) (pair : Symbols l.d)
    (b h K s actual claimed : ℕ) (select : Packet n l.d l.blocks → Selector n K h)
    (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (A : readings m l.header = actual)
    (D : readings m (l.header+1) = claimed) (table : StoredRows (readings m) claimed rows)
    (space : Space l w n b h K s (readings pub 0) actual claimed) (bc : l.bc = h*b)
    (labelFit : l.d^(n+1) ≤ 2^w) (packetFit : packetTrials n l.d l.blocks*(h*s) < 2^w)
    (capFit : declarationCap n l.d l.blocks b h s < 2^w)
    (stored : ∀ p : {p : Packet n l.d l.blocks // p.1.1 i = pair},
      SelectorRead.Stored (readings m) (l.bank+packetIndex p.val*bankWidth n b h K s) (select p.val))
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = pair.val.1.val) (right : readings r 15 = pair.val.2.val) :
    let row := Sym2.mk pair.val.1 pair.val.2
    let values := subtotals itemRow (crossCount b s select) i row
    TestRun pub mac (strictChecked n b h K s) r m (strictTicks n b h K s l.blocks i pair)
      (∀ j, values j = rows row j)
      (Return h actual (head l n b h K s) (readings r) (readings m) values) := by
  intro row values
  let hd := head l n b h K s
  let claim := atPair claimed l.d n pair.val.1.val pair.val.2.val
  have lim := row_before_bank space pair.val.1 pair.val.2
  have bank := bank_le_head l n b h K s
  have ca := space.beforeClaim
  have cb := space.beforeBank
  have endRoom := space.endRoom
  apply role_run pub mac r m l i pair.val.1 pair.val.2 b h K s actual claimed _ _ _ values
    loaded A D space h0 h1 axis left right (strictChecked_keeps n b h K s)
  intro t mt clearState same
  have cfg := clearState.cfg
  rw [bc] at cfg
  have h8 : readings t 8 = hd := clearState.descriptor
  have packet : Owned.packetReady (blocks := l.blocks) i pair (bankWidth n b h K s) l.bank 0 (.ofWords t mt) :=
    clearState.packet pair.property
  have room : PacketTally.Rooms w n l.d l.blocks K h actual (hd+8) (readings t 8) l.bank (bankWidth n b h K s) :=
    by rw [h8]; exact packetRooms space
  have header : PacketTally.Header (readings mt) (readings t 8) n K h actual (hd+8) s := by rw [h8]; exact clearState.header
  have words (j : Fin (n+1)) : readings mt (claim+j.val) = rows row j :=
    (same _ (claimProtected space _ _ j)).trans (atPair_stored table _ _ pair.property.le j)
  have store (p : {p : Packet n l.d l.blocks // p.1.1 i = pair}) :
      SelectorRead.Stored (readings mt) (l.bank+packetIndex p.val*bankWidth n b h K s) (select p.val) := by
    intro j
    have inter := packetWord_between (b := b) (s := s) p.val j
    exact (same _ ⟨.inr (by omega),.inl inter.2⟩).trans (stored p j)
  apply (strictTail_run pub mac t mt i pair b s actual (hd+8) l.bank (bankWidth n b h K s) claim
    (readings r 7) select (rows row) packet cfg header room space.frameFit.endpoints labelFit space.dimension
    packetFit store (fun j => (subtotal_le_cap select i j row).trans_lt capFit) clearState.zeros
    clearState.declared clearState.saved words (claimOutside space _ _) (by dsimp only [claim]; omega)).mono le_rfl Iff.rfl
  rintro z ⟨v,rr,out⟩
  refine ⟨v,rr,fun x hx => out x ⟨hx.1,?_⟩⟩
  rcases hx.2 with a|a
  · exact .inl (by dsimp only [hd]; omega)
  · exact .inr a

/-- The diagonal role checks one scalar orientation against its actual public
row, with exactly the same per-incidence scratch reset and restored cursors. -/
theorem diagonalChecked_run (r : Bank w) (m : Memory w) (l : OwnedRowSetup.Layout) (i : Fin (n+1)) (a : Fin l.d)
    (b h K s actual claimed : ℕ) (select : Packet n l.d l.blocks → Selector n K h)
    (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (A : readings m l.header = actual)
    (D : readings m (l.header+1) = claimed) (table : StoredRows (readings m) claimed rows)
    (space : Space l w n b h K s (readings pub 0) actual claimed) (bc : l.bc = h*b)
    (labelFit : l.d^(n+1) ≤ 2^w) (capFit : declarationCap n l.d l.blocks b h s < 2^w)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = a.val) (right : readings r 15 = a.val) :
    let row := Sym2.mk a a
    let values := subtotals itemRow (crossCount b s select) i row
    TestRun pub mac (diagonalChecked n b h K s) r m (diagonalTicks n b h K s l.blocks i a)
      (∀ j, values j = rows row j)
      (Return h actual (head l n b h K s) (readings r) (readings m) values) := by
  intro row values
  let claim := atPair claimed l.d n a.val a.val
  have lim := row_before_bank space a a
  have bank := bank_le_head l n b h K s
  have ca := space.beforeClaim
  have cb := space.beforeBank
  have endRoom := space.endRoom
  apply role_run pub mac r m l i a a b h K s actual claimed _ _ _ values loaded A D space h0 h1 axis
    left right (diagonalChecked_keeps n b h K s)
  intro t mt clearState same
  have cfg := clearState.cfg
  rw [bc] at cfg
  have words (j : Fin (n+1)) : readings mt (claim+j.val) = rows row j :=
    (same _ (claimProtected space _ _ j)).trans (atPair_stored table _ _ le_rfl j)
  apply (diagonalTail_run pub mac t mt i a b s actual claim (readings r 7) select (rows row) cfg
    space.frameFit.endpoints labelFit space.dimension (by omega)
    (fun j => (subtotal_le_cap select i j row).trans_lt capFit) clearState.zeros clearState.declared
    clearState.saved words (fun j => (claimOutside space _ _ j).1) (by dsimp only [claim]; omega)).mono le_rfl Iff.rfl
  rintro z ⟨v,rr,out⟩
  exact ⟨v,rr,fun x hx => out x hx.1⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end
