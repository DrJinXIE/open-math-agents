-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0308x1
import OAI.Fused.B0310
import OAI.Fused.B0197x1
import OAI.Fused.B0253x1
import OAI.Fused.B0261x0
import OAI.Fused.B0309x2
import OAI.Fused.B0233x2

-- SOURCE OAI.Computability.BorderVNP.CubeTeamPrivateKeysRows
section
/-! # Ordered private keys of each actual grouping-symbol view -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical

variable {n d blocks b h K s : ℕ} (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))

/-- The local private part of a strict row follows the mixed-radix packet
counter and the native body order within each selected packet. -/
def strictPrivateKeys (b s : ℕ) (pair : Symbols d) (high : Bool) : List (Assignment.BitIndex b s select) :=
  (packetVisits blocks i pair).flatMap fun p => packetPrivateKeys b s select i p high

/-- The endpoint's packet scan contains exactly its own physical private bits. -/
theorem strictPrivateKeys_mem (b s : ℕ) (pair : Symbols d) (high : Bool) (k : Assignment.BitIndex b s select) :
    k ∈ strictPrivateKeys select i b s pair high ↔ privateView i k = some (symbolView pair high) := by
  simp only [strictPrivateKeys,List.mem_flatMap,mem_packetVisits,packetPrivateKeys_mem,privateView_strict]

/-- No two packets in a directed row share a private bit identity. -/
theorem strictPrivateKeys_nodup (b s : ℕ) (pair : Symbols d) (high : Bool) :
    (strictPrivateKeys select i b s pair high).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun p _ => packetPrivateKeys_nodup b s select i p high,(packetVisits_nodup blocks i pair).imp ?_⟩
  intro p q ne
  exact List.disjoint_left.mpr fun k hp hq => ne (congrArg Prod.fst (Option.some.inj
    (((packetPrivateKeys_mem ..).mp hp).symm.trans ((packetPrivateKeys_mem ..).mp hq))))

/-- On the diagonal the private loop emits one guess for each selected
singleton slot. In a strict row only the packet body has private positions. -/
def rowPrivateKeys (b s : ℕ) (v : Fin d × Fin d) : List (Assignment.BitIndex b s select) :=
  if lo : v.1 < v.2 then strictPrivateKeys select i b s ⟨v,lo⟩ false
  else if hi : v.2 < v.1 then strictPrivateKeys select i b s ⟨v.swap,hi⟩ true
  else (singleVisits blocks (h*b) i v.1 v.2).map Sum.inl

/-- A private physical bit appears in precisely its directed row. -/
theorem rowPrivateKeys_mem (b s : ℕ) (v : Fin d × Fin d) (k : Assignment.BitIndex b s select) :
    k ∈ rowPrivateKeys select i b s v ↔ privateView i k = some v := by
  obtain ⟨a,c⟩ := v
  rcases lt_trichotomy a c with lo | rfl | hi
  · exact (show rowPrivateKeys select i b s (a,c) = strictPrivateKeys select i b s ⟨(a,c),lo⟩ false by
      simp [rowPrivateKeys,lo]) ▸ strictPrivateKeys_mem select i b s ⟨(a,c),lo⟩ false k
  · rw [privateView_diagonal]
    simp only [rowPrivateKeys,lt_self_iff_false,dite_false,List.mem_map,mem_singleVisits]
    constructor
    · rintro ⟨z,⟨hs,ht⟩,rfl⟩
      exact ⟨z,rfl,hs,ht⟩
    · rintro ⟨z,rfl,hs,ht⟩
      exact ⟨z,⟨hs,ht⟩,rfl⟩
  · have eq : rowPrivateKeys select i b s (a,c) = strictPrivateKeys select i b s ⟨(c,a),hi⟩ true := by
      simp [rowPrivateKeys,hi,hi.not_gt]
    rw [eq]
    exact strictPrivateKeys_mem select i b s ⟨(c,a),hi⟩ true k

/-- Native trials visit each private position of a directed row at most once. -/
theorem rowPrivateKeys_nodup (b s : ℕ) (v : Fin d × Fin d) : (rowPrivateKeys select i b s v).Nodup := by
  unfold rowPrivateKeys
  split
  · exact strictPrivateKeys_nodup ..
  · split
    · exact strictPrivateKeys_nodup ..
    · exact (singleVisits_nodup ..).map Sum.inl_injective

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowFrame
section
/-! # Control and register preservation of the native per-role declaration checks

The inner tallies retain the outer loop cursors, both saved addresses, and the
fixed data used by the following comparison. The full row verifiers include
the header installation and restore the caller's vertex cursor before returning.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Constants

/-- Fixed arithmetic literals only write register 58. -/
private theorem literalKeeps (bits : List Bool) (k : Reg) (ne : k ≠ 58) : (literal bits).keeps k = true := by
  induction bits with
  | nil => simp [literal,Code.keeps,ne]
  | cons b bs ih => cases b <;> simp [literal,Code.keeps,ne,ih]

private theorem detOfUnsigned (c : Code) (h : c.unsigned = true) : c.deterministic = true := by
  induction c <;> simp_all [Code.unsigned,Code.deterministic]

private theorem candidatesKeep (n : ℕ) (k : Reg) (hk : k ∈ ([0,1,5,9,22,23,59,61] : List Reg)) :
    (Owned.packetCandidate n).keeps k = true ∧ (Owned.singleCandidate n).keeps k = true := by
  induction n with
  | zero =>
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  | succ n ih =>
    have unfoldCandidate :
        (Owned.packetCandidate (n+1)).keeps k = ((Owned.packetCandidate n).keeps k && true) ∧
        (Owned.singleCandidate (n+1)).keeps k = (Owned.singleCandidate n).keeps k := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
    simp only [unfoldCandidate.1,unfoldCandidate.2,Bool.and_true,ih,and_self]

/-- Each scalar orientation preserves the row verifier's persistent word registers. -/
theorem diagonalTally_keeps (n : ℕ) (k : Reg) (hk : k ∈ ([0,1,5,9,22,23,59,61] : List Reg)) :
    (SingleTally.oriented n).keeps k = true := by
  have h := (candidatesKeep n k hk).2
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals change ((Owned.singleCandidate n).keeps _ && true) = true
  all_goals simpa only [Bool.and_true] using h

/-- The packet loop and both scalar orientations preserve all the words needed
at the final comparison, including the saved claim address and vertex cursor. -/
theorem strictTally_keeps (n : ℕ) (k : Reg) (hk : k ∈ ([0,1,5,9,22,23,59,61] : List Reg)) :
    (DeclaredRow.strict n).keeps k = true := by
  have p := (candidatesKeep n k hk).1
  have s := diagonalTally_keeps n k hk
  have expand : (DeclaredRow.strict n).keeps k =
      (((Owned.packetCandidate n).keeps k && true) &&
        ((SingleTally.oriented n).keeps k && (SingleTally.oriented n).keeps k)) := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  simp only [expand,p,s,Bool.and_true]

private theorem setupKeeps (n b h K s : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (setup n b h K s).keeps k = true := by
  rcases hk with rfl|rfl
  all_goals
    simp (config := {decide := true}) [setup,prime,metadata,OwnedRowSetup.parameters,pushLiteral,
      Code.block,Code.keeps,literalKeeps]

/-- The complete strict-row verifier never assigns either outer unordered-pair loop register. -/
theorem strictChecked_keeps (n b h K s : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (strictChecked n b h K s).keeps k = true := by
  have su := setupKeeps n b h K s k hk
  have t := DeclaredRow.strict_keeps n k hk
  rcases hk with rfl|rfl
  all_goals change ((setup n b h K s).keeps _ && (true && ((DeclaredRow.strict n).keeps _ && true))) = true
  all_goals simp only [su,t,Bool.and_true]

/-- The complete diagonal-row verifier preserves the same outer cursor and bound. -/
theorem diagonalChecked_keeps (n b h K s : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (diagonalChecked n b h K s).keeps k = true := by
  have su := setupKeeps n b h K s k hk
  have t := DeclaredRow.diagonal_keeps n k hk
  rcases hk with rfl|rfl
  all_goals change ((setup n b h K s).keeps _ && (true && ((SingleTally.oriented n).keeps _ && true))) = true
  all_goals simp only [su,t,Bool.and_true]

private theorem candidates (n : ℕ) :
    (Owned.packetCandidate n).unsigned = true ∧ (Owned.singleCandidate n).unsigned = true ∧
    (Owned.packetCandidate n).withoutAccept = true ∧ (Owned.singleCandidate n).withoutAccept = true := by
  induction n with
  | zero => decide
  | succ n ih =>
    change ((Owned.packetCandidate n).unsigned && true) = true ∧ (Owned.singleCandidate n).unsigned = true ∧
      ((Owned.packetCandidate n).withoutAccept && true) = true ∧ (Owned.singleCandidate n).withoutAccept = true
    simpa only [Bool.and_true] using ih

/-- The singleton tally uses positive, choice-free instructions. -/
theorem diagonalTally_unsigned (n : ℕ) : (SingleTally.oriented n).unsigned = true := by
  change ((Owned.singleCandidate n).unsigned && true) = true
  simp [(candidates n).2.1]

/-- The complete strict tally uses positive, choice-free instructions. -/
theorem strictTally_unsigned (n : ℕ) : (DeclaredRow.strict n).unsigned = true := by
  change (((Owned.packetCandidate n).unsigned && true) &&
    ((SingleTally.oriented n).unsigned && (SingleTally.oriented n).unsigned)) = true
  simp [(candidates n).1,diagonalTally_unsigned]

/-- Every returning execution of the singleton tally is deterministic. -/
theorem diagonalTally_deterministic (n : ℕ) : (SingleTally.oriented n).deterministic = true :=
  detOfUnsigned _ (diagonalTally_unsigned n)

/-- Every returning execution of the strict tally is deterministic. -/
theorem strictTally_deterministic (n : ℕ) : (DeclaredRow.strict n).deterministic = true :=
  detOfUnsigned _ (strictTally_unsigned n)

private theorem diagonalTallyReturns (n : ℕ) : (SingleTally.oriented n).withoutAccept = true := by
  change ((Owned.singleCandidate n).withoutAccept && true) = true
  simp [(candidates n).2.2.2]

private theorem strictTallyReturns (n : ℕ) : (DeclaredRow.strict n).withoutAccept = true := by
  change (((Owned.packetCandidate n).withoutAccept && true) &&
    ((SingleTally.oriented n).withoutAccept && (SingleTally.oriented n).withoutAccept)) = true
  simp [(candidates n).2.2.1,diagonalTallyReturns]

private theorem setupUnsigned (n b h K s : ℕ) : (setup n b h K s).unsigned = true := by
  simp (config := {decide := true}) [setup,prime,metadata,pushLiteral,OwnedRowSetup.parameters_unsigned,
    Code.block,Code.unsigned,(literal_unsigned _).1]

private theorem setupReturns (n b h K s : ℕ) : (setup n b h K s).withoutAccept = true := by
  simp (config := {decide := true}) [setup,prime,metadata,pushLiteral,OwnedRowSetup.parameters,
    Code.block,Code.withoutAccept,(literal_unsigned _).2]

/-- The complete strict-row verifier emits only unsigned, choice-free events. -/
theorem strictChecked_unsigned (n b h K s : ℕ) : (strictChecked n b h K s).unsigned = true := by
  change ((setup n b h K s).unsigned && (true && ((DeclaredRow.strict n).unsigned && true))) = true
  simp [setupUnsigned,strictTally_unsigned]

/-- The complete diagonal-row verifier emits only unsigned, choice-free events. -/
theorem diagonalChecked_unsigned (n b h K s : ℕ) : (diagonalChecked n b h K s).unsigned = true := by
  change ((setup n b h K s).unsigned && (true && ((SingleTally.oriented n).unsigned && true))) = true
  simp [setupUnsigned,diagonalTally_unsigned]

/-- The whole strict role returns to its continuation on a successful execution. -/
theorem strictChecked_withoutAccept (n b h K s : ℕ) : (strictChecked n b h K s).withoutAccept = true := by
  change ((setup n b h K s).withoutAccept && (true && ((DeclaredRow.strict n).withoutAccept && true))) = true
  simp [setupReturns,strictTallyReturns]

/-- The whole diagonal role returns to its continuation on a successful execution. -/
theorem diagonalChecked_withoutAccept (n b h K s : ℕ) : (diagonalChecked n b h K s).withoutAccept = true := by
  change ((setup n b h K s).withoutAccept && (true && ((SingleTally.oriented n).withoutAccept && true))) = true
  simp [setupReturns,diagonalTallyReturns]

/-- The complete strict-row verifier has at most one returning execution. -/
theorem strictChecked_deterministic (n b h K s : ℕ) : (strictChecked n b h K s).deterministic = true :=
  detOfUnsigned _ (strictChecked_unsigned n b h K s)

/-- The complete diagonal-row verifier has at most one returning execution. -/
theorem diagonalChecked_deterministic (n b h K s : ℕ) : (diagonalChecked n b h K s).deterministic = true :=
  detOfUnsigned _ (diagonalChecked_unsigned n b h K s)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowAddress
section
/-! # Addressing the declared coordinate row and bounding the actual workspaces -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Physical.Owned
open OwnedRowSetup

/-- Beginning of the temporary descriptor immediately after the global packet bank. -/
def head (l : Layout) (n b h K s : ℕ) : ℕ :=
  metadataHead l.bank (packetTrials n l.d l.blocks) (l.d*l.d) (bankWidth n b h K s)

/-- Native row-major address of one ordered group pair. -/
def atPair (base d n lo hi : ℕ) := base + (lo*d+hi)*(n+1)

/-- Address and arithmetic constraints on the actual primary and secondary arrays,
physical packet reservation, and fixed local template. -/
structure Space (l : Layout) (w n b h K s frame actual claimed : ℕ) : Prop where
  frameFit : l.Fits w n frame
  beforeHeader : frame+63 < l.header
  beforeActual : l.header+8 < actual
  beforeClaim : actual+(n+1) ≤ claimed
  beforeBank : claimed+l.d*l.d*(n+1) ≤ l.bank
  endRoom : head l n b h K s+8+h < 2^w
  trials : packetTrials n l.d l.blocks < 2^w
  width : selectorWidth n K h < 2^w
  count : Fintype.card (Selector n K h) < 2^w
  stride : bankWidth n b h K s < 2^w
  positive : 0 < bankWidth n b h K s
  edges : Fintype.card (Edge (n+1)) < 2^w
  dimension : n+1 < 2^w
  edgeWidth : s < 2^w

theorem bank_le_head (l : Layout) (n b h K s : ℕ) : l.bank ≤ head l n b h K s := by
  simp [head,metadataHead]

/-- Every addressed coordinate of the given group pair is before the packet reservation. -/
theorem row_before_bank {l : Layout} {w n b h K s frame actual claimed : ℕ}
    (space : Space l w n b h K s frame actual claimed) (lo hi : Fin l.d) :
    atPair claimed l.d n lo.val hi.val + (n+1) ≤ l.bank := by
  have key : lo.val*l.d+hi.val+1 ≤ l.d*l.d := by
    calc
      _ ≤ (lo.val+1)*l.d := by have := hi.isLt; rw [Nat.add_mul,one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ lo.isLt
  have hle := Nat.mul_le_mul_right (n+1) key
  rw [Nat.add_mul,one_mul] at hle
  have bound := space.beforeBank
  unfold atPair
  omega

/-- Any register kept syntactically by a native fragment is unchanged on its
actual bounded return, alongside the full stated return predicate. -/
theorem withKeptRegs {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {r : Bank w} {m : Memory w} {cost : ℕ} {P : NatState → Prop}
    (ret : BoundedRun pub mac c r m cost P) :
    BoundedRun pub mac c r m cost (fun z => P z ∧ ∀ k, c.keeps k = true → z.reg k = readings r k) := by
  obtain ⟨es,t,mt,run,hcost,ok⟩ := ret
  exact ⟨es,t,mt,run,hcost,ok,fun k hk => congrArg Fin.val (run.keepsReg hk)⟩

/-- The local address setup reads the physical H[1] word and calculates exactly
the row declared for the two sorted group symbols. -/
theorem rowAddress_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (d actual claimed header : ℕ) (lo hi : Fin d)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (h5 : readings r 5 = n)
    (h9 : readings r 9 = actual) (h10 : readings r 10 = d)
    (h14 : readings r 14 = lo.val) (h15 : readings r 15 = hi.val)
    (pH : frameField (readings pub) (readings m) 63 = header) (hD : readings m (header+1) = claimed)
    (primary : readings pub 0+63 < 2^w) (secondary : header+1 < 2^w) (dim : n+1 < 2^w)
    (room : atPair claimed d n lo.val hi.val+(n+1) ≤ 2^w) :
    BoundedRun pub mac rowAddress r m rowAddress.slots (fun z =>
      z.reg 56 = 0 ∧ z.reg 57 = n+1 ∧ z.reg 58 = actual ∧ z.reg 59 = atPair claimed d n lo.val hi.val ∧
      z.mem = readings m ∧ ∀ k : Reg, rowAddress.keeps k = true → z.reg k = readings r k) := by
  have sa := CubeLengths.fieldSafe (w := w) 59 1 (readings pub) (readings m) (readings r) primary
    (by rw [pH,show (1 : Word 8).val = 1 by decide]; exact secondary)
  have num : lo.val*d+hi.val ≤ (lo.val*d+hi.val)*(n+1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (lo.val*d+hi.val) (by omega : 1 ≤ n+1)
  have safe : rowAddress.safeReadOnly w (readings pub) (readings m) (readings r) := by
    simp (config := {decide := true}) [rowAddress,Code.block,Code.safeReadOnly,Code.evalNat,
      CubeLengths.fieldValue,addressOpFits,addressOp,sa,pH,hD,h1,h5,h10,h14,h15]
    unfold atPair at room
    omega
  obtain ⟨es,t,run,cap,e⟩ := rowAddress.runReadOnly pub mac m r safe
  refine ⟨es,t,m,run,cap,?_,?_,?_,?_,rfl,fun k hk => congrArg Fin.val (run.keepsReg hk)⟩ <;>
    change readings t _ = _ <;>
    simp (config := {decide := true}) [e,rowAddress,Code.block,Code.evalNat,CubeLengths.fieldValue,
      atPair,addressOp,pH,hD,h0,h1,h5,h9,h10,h14,h15]

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowSetup
section
/-! # Complete physical setup for verifying one owned cube declaration row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally OwnedRowSetup

/-- Shape registers, real temporary descriptor and addressed declaration produced
by local setup. The strict iterator is available precisely for distinct endpoints. -/
structure Ready (l : Layout) {n : ℕ} (b h K s actual claim vertex : ℕ) (i : Fin (n+1))
    (lo hi : Fin l.d) (z : NatState) : Prop where
  cfg : SingleTally.Config i lo hi actual (l.blocks*l.bc) z
  packet : ∀ eqn : lo < hi, Owned.packetReady (blocks := l.blocks) i ⟨(lo,hi),eqn⟩ (bankWidth n b h K s) l.bank 0 z
  descriptor : z.reg 8 = head l n b h K s
  header : PacketTally.Header z.mem (head l n b h K s) n K h actual (head l n b h K s+8) s
  zero : z.reg 56 = 0
  dim : z.reg 57 = n+1
  base : z.reg 58 = actual
  declared : z.reg 59 = claim
  saved : z.reg 61 = vertex

/-- The native setup produces the full addressed input for tallying and leaves
every other memory word, including all claims and packet bits, unchanged. -/
theorem setup_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (i : Fin (n+1)) (lo hi : Fin l.d)
    (b h K s actual claimed : ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (A : readings m l.header = actual)
    (D : readings m (l.header+1) = claimed) (space : Space l w n b h K s (readings pub 0) actual claimed)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = lo.val) (right : readings r 15 = hi.val) :
    let hd := head l n b h K s
    let claim := atPair claimed l.d n lo.val hi.val
    BoundedRun pub mac (setup n b h K s) r m (setup n b h K s).slots (fun z =>
      Ready l b h K s actual claim (readings r 7) i lo hi z ∧
      ∀ x, x < hd ∨ hd+8 ≤ x → z.mem x = readings m x) := by
  intro hd claim
  have bank := bank_le_head l n b h K s
  have fr := space.beforeHeader
  have hA := space.beforeActual
  have hD := space.beforeClaim
  have hB := space.beforeBank
  have small := space.endRoom
  have H : l.header+8 < hd := by dsimp only [hd]; omega
  have F : (pub 0).val+63 < hd := by change readings pub 0+63 < hd; omega
  have lim := row_before_bank space lo hi
  have stride := space.positive
  have prod : packetTrials n l.d l.blocks*(l.d*l.d) < 2^w := by
    let k := packetTrials n l.d l.blocks*(l.d*l.d)
    have hk : k ≤ k * bankWidth n b h K s := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left k stride
    change l.bank + k*bankWidth n b h K s + 8 + h < 2^w at small
    change k < 2^w
    omega
  apply (prime_run pub mac r m l i lo hi b h K s loaded space.frameFit space.trials space.width
    space.count space.stride h0 h1 axis left right).seq
  rintro u mu ⟨pr,pm⟩
  change readings mu = readings m at pm
  have pH : readings mu ((pub 0).val+63) = l.header := by rw [pm]; exact loaded.header
  have aH : readings mu l.header = actual := by rw [pm,A]
  apply (metadata_run pub mac u mu n K h s l.bank (packetTrials n l.d l.blocks) (l.d*l.d)
    (bankWidth n b h K s) l.header actual pr.one pr.dim pr.width pr.count pr.square pr.stride
    pr.bank pr.trials pr.literalOne pH aH F (by omega : l.header < hd) prod space.endRoom
    space.edges space.dimension space.edgeWidth).seq
  rintro v mv ⟨vr8,vr9,desc,mem,regs⟩
  have pH' : frameField (readings pub) (readings mv) 63 = l.header :=
    (mem ((pub 0).val+63) (.inl F)).trans pH
  have dH' : readings mv (l.header+1) = claimed :=
    (mem _ (.inl (by omega : l.header+1 < hd))).trans ((congrFun pm _).trans D)
  have value (j : Reg) (hj : j ∉ ([8,9,50,51,53,58,62,63] : List Reg)) : readings v j = readings u j :=
    regs j hj
  apply (rowAddress_run pub mac v mv l.d actual claimed l.header lo hi
    ((value 0 (by decide)).trans pr.zero) ((value 1 (by decide)).trans pr.one) ((value 5 (by decide)).trans pr.dim)
    vr9 ((value 10 (by decide)).trans pr.radix) ((value 14 (by decide)).trans pr.left)
    ((value 15 (by decide)).trans pr.right) pH' dH' space.frameFit.primary (by have := space.frameFit.header; omega)
    space.dimension (by omega)).mono le_rfl
  rintro z ⟨start,dim,base,declared,zm,keep⟩
  have preserved (j : Reg) (hj : rowAddress.keeps j = true)
      (j' : j ∉ ([8,9,50,51,53,58,62,63] : List Reg)) : z.reg j = readings u j := (keep j hj).trans (value j j')
  refine ⟨⟨?_,?_,(keep 8 (by decide)).trans vr8,zm ▸ desc,start,dim,base,declared,
    (preserved 61 (by decide) (by decide)).trans pr.saved⟩,fun x hx => (congrFun zm x).trans
    ((mem x hx).trans (congrFun pm x))⟩
  · constructor
    all_goals first | exact (keep 9 (by decide)).trans vr9 | apply (preserved _ (by decide) (by decide)).trans
    all_goals first | exact pr.zero | exact pr.one | exact pr.dim | exact pr.tail | exact pr.place | exact pr.radix
                    | exact pr.left | exact pr.right | exact pr.bits
  · intro good
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply (preserved _ (by decide) (by decide)).trans
    all_goals first | exact pr.zero | exact pr.one | exact pr.two | exact pr.radix | exact pr.square
                    | exact pr.squarePlace | exact pr.blocks | exact pr.left | exact pr.right
                    | exact pr.stride | exact pr.bank | exact pr.cursor | exact pr.trials

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowSpace
section
/-! # Address separation and arithmetic bounds for the physical per-role tally -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally OwnedRowSetup

variable {l : Layout} {w n b h K s frame actual claimed : ℕ}

/-- The descriptor starts at the exclusive end of the global packet allocation. -/
theorem head_eq (l : Layout) (n b h K s : ℕ) : head l n b h K s =
    l.bank + (l.d*l.d)^(n+1)*2*l.blocks*bankWidth n b h K s := by
  unfold head metadataHead packetTrials
  rw [pow_succ]
  ring

/-- A legal selector prefix fits its physical packet's reservation. -/
theorem selector_room (n b h K s : ℕ) : selectorWidth n K h ≤ bankWidth n b h K s := by
  unfold bankWidth supplyBase
  omega

/-- Every packet ordinal occupies a position in the reserved oriented rectangular bank. -/
theorem index_lt {d blocks : ℕ} (p : Packet n d blocks) : packetIndex p < (d*d)^(n+1)*2*blocks := by
  let x := finFunctionFinEquiv (fun j => finProdFinEquiv (p.1.1 j).val)
  have hx : x.val < (d*d)^(n+1) := x.isLt
  have hb := Bool.toNat_le p.1.2
  have up : x.val*2+p.1.2.toNat+1 ≤ (d*d)^(n+1)*2 := by omega
  have mul := Nat.mul_le_mul_right blocks up
  rw [Nat.add_mul,one_mul] at mul
  change (x.val*2+p.1.2.toNat)*blocks+p.2.val < _
  have := p.2.isLt
  omega

/-- Every actual selector bit lies after the shared declaration array and before
the temporary native descriptor. -/
theorem packetWord_between (p : Packet n l.d l.blocks) (j : Fin (selectorWidth n K h)) :
    let x := l.bank+packetIndex p*bankWidth n b h K s+j.val
    l.bank ≤ x ∧ x < head l n b h K s := by
  intro x
  have hp := Nat.mul_le_mul_right (bankWidth n b h K s) (index_lt p)
  rw [Nat.succ_mul] at hp
  have hj := j.isLt.trans_le (selector_room n b h K s)
  dsimp only [x]
  rw [head_eq]
  omega

/-- Actual nonoverlapping reservations furnish all packet-tallier room and
preservation facts, including its full metadata and rectangular bank. -/
theorem packetRooms (space : Space l w n b h K s frame actual claimed) :
    PacketTally.Rooms w n l.d l.blocks K h actual (head l n b h K s+8) (head l n b h K s)
      l.bank (bankWidth n b h K s) := by
  have bound := space.endRoom
  have bank := bank_le_head l n b h K s
  have ac := space.beforeClaim
  have cl := space.beforeBank
  refine ⟨by omega,space.trials,space.positive,selector_room ..,(head_eq l n b h K s) ▸ (by omega),
    by omega,by omega,.inr (by omega),?_,?_⟩
  · intro k hk
    exact ⟨.inr (by omega),.inl (by omega)⟩
  · intro a left right
    rw [← head_eq] at right
    exact ⟨.inr (by omega),.inl (by omega)⟩

/-- Claims are protected from the local subtotal and the packet decoder's digit writes. -/
theorem claimOutside (space : Space l w n b h K s frame actual claimed) (lo hi : Fin l.d)
    (j : Fin (n+1)) :
    PacketTally.Outside n h actual (head l n b h K s+8) (atPair claimed l.d n lo.val hi.val+j.val) := by
  have bank := row_before_bank space lo hi
  have bankEnd := bank_le_head l n b h K s
  have ac := space.beforeClaim
  have start : claimed ≤ atPair claimed l.d n lo.val hi.val := by simp [atPair]
  have hi := j.isLt
  exact ⟨.inr (by omega),.inl (by omega)⟩

/-- The numerical declaration cap bounds every recomputed incident subtotal at
every grouping coordinate, even before the least-coordinate check. -/
theorem subtotal_le_cap {d blocks : ℕ} (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (pair : Sym2 (Fin d)) :
    subtotals itemRow (crossCount b s select) i pair j ≤ declarationCap n d blocks b h s := by
  apply le_trans _ (cutWidth_le_cap b s select j)
  rw [← sum_pair_lengths b s select i j]
  exact Finset.single_le_sum (f := fun row => subtotals itemRow (crossCount b s select) i row j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ pair)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowCleared
section
/-! # Preserving the actual descriptor while clearing a local declaration row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally OwnedRowSetup

/-- Register and memory facts supplied to the full local tally after its zero fill. -/
structure Cleared (l : Layout) {n : ℕ} (b h K s actual claim vertex : ℕ) (i : Fin (n+1))
    (lo hi : Fin l.d) (z : NatState) : Prop where
  cfg : SingleTally.Config i lo hi actual (l.blocks*l.bc) z
  packet : ∀ eqn : lo < hi, Owned.packetReady (blocks := l.blocks) i ⟨(lo,hi),eqn⟩ (bankWidth n b h K s) l.bank 0 z
  descriptor : z.reg 8 = head l n b h K s
  header : PacketTally.Header z.mem (head l n b h K s) n K h actual (head l n b h K s+8) s
  declared : z.reg 59 = claim
  saved : z.reg 61 = vertex
  zeros : ∀ j : Fin (n+1), z.mem (actual+j.val) = 0

/-- Clearing from the addressed setup zeros this role's own subtotal and leaves
the eight-word descriptor, all packet selectors and the true declaration intact. -/
theorem clearReady_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (i : Fin (n+1)) (lo hi : Fin l.d)
    (b h K s actual claim vertex : ℕ)
    (ready : Ready l b h K s actual claim vertex i lo hi (.ofWords r m))
    (before : actual+(n+1) ≤ head l n b h K s) (endRoom : actual+(n+1) ≤ 2^w) :
    BoundedRun pub mac clear r m (4*(n+1)+1) (fun z =>
      Cleared l b h K s actual claim vertex i lo hi z ∧
      ∀ x, x < actual ∨ actual+(n+1) ≤ x → z.mem x = readings m x) := by
  apply (withKeptRegs (clear_run pub mac r m actual (n+1) ready.cfg.zero ready.cfg.one ready.zero
    ready.dim ready.base endRoom)).mono le_rfl
  rintro z ⟨mem,reg⟩
  have old (x : ℕ) (hx : x < actual ∨ actual+(n+1) ≤ x) : z.mem x = readings m x := by
    rw [mem]
    simp [zeroPrefix,show ¬(actual ≤ x ∧ x < actual+(n+1)) by omega]
  have retain (k : ℕ) : z.mem (head l n b h K s+k) = readings m (head l n b h K s+k) := old _ (.inr (by omega))
  refine ⟨⟨?_,?_,(reg 8 (by decide)).trans ready.descriptor,?_,
    (reg 59 (by decide)).trans ready.declared,(reg 61 (by decide)).trans ready.saved,?_⟩,old⟩
  · apply ready.cfg.transfer
    intro k hk _ _
    exact reg k ((by decide : ∀ k : Reg, k.val < 24 → clear.keeps k = true) k hk)
  · intro good
    obtain ⟨e0,e1,e2,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19⟩ := ready.packet good
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply (reg _ (by decide)).trans
    all_goals assumption
  · obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩ := ready.header
    exact ⟨(retain 0).trans e0,(retain 1).trans e1,(retain 2).trans e2,(retain 3).trans e3,
      (retain 4).trans e4,(retain 5).trans e5,(retain 6).trans e6,(retain 7).trans e7⟩
  · intro j
    rw [mem]
    simp [zeroPrefix,j.isLt]

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowRole
section
/-! # Combining the genuine local initialization with the guarded role traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube OwnedRowSetup

/-- Words unaffected by a complete role tally. Its only mutable intervals
are the temporary subtotal and the consecutive descriptor and digit scratch. -/
def Protected (n h actual descriptor x : ℕ) : Prop :=
  (x < actual ∨ actual+(n+1) ≤ x) ∧ (x < descriptor ∨ descriptor+8+h ≤ x)

/-- A complete verified row restores all three caller cursors and the physically
recomputed row. All data outside its two temporary reservations survives. -/
structure Return {n : ℕ} (h actual descriptor : ℕ) (r : Reg → ℕ) (m : ℕ → ℕ)
    (values : Fin (n+1) → ℕ) (z : NatState) : Prop where
  vertex : z.reg 7 = r 7
  cursor : z.reg 22 = r 22
  bound : z.reg 23 = r 23
  row : ∀ j : Fin (n+1), z.mem (actual+j.val) = values j
  outside : ∀ x, Protected n h actual descriptor x → z.mem x = m x

private theorem keptTest {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {c : Code}
    {r : Bank w} {m : Memory w} {cost : ℕ} {ok : Prop} {P : NatState → Prop}
    (ret : TestRun pub mac c r m cost ok P) :
    TestRun pub mac c r m cost ok (fun z => P z ∧ ∀ k, c.keeps k = true → z.reg k = readings r k) :=
  ⟨fun good => withKeptRegs (ret.complete good), fun run => ⟨(ret.sound run).1,(ret.sound run).2,
    fun _ hk => congrArg Fin.val (run.keepsReg hk)⟩⟩

/-- A row-major stored public table supplies the exact addressed vector for a
sorted pair, including the diagonal case. -/
theorem atPair_stored {d n base : ℕ} {m : ℕ → ℕ} {rows : Sym2 (Fin d) → Fin (n+1) → ℕ}
    (stored : CubeLengths.StoredRows m base rows) (lo hi : Fin d) (sort : lo ≤ hi)
    (j : Fin (n+1)) : m (atPair base d n lo.val hi.val+j.val) = rows (Sym2.mk lo hi) j := by
  simpa only [CubeLengths.entryOrder_val,ite_eq_left sort,atPair,Nat.add_assoc] using stored lo hi j

/-- Generic concrete sequence for a strict or diagonal role. The only dependent
callback below is the already-implemented native tally body, supplied at its
true cleared physical state. -/
theorem role_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (i : Fin (n+1)) (lo hi : Fin l.d)
    (b h K s actual claimed : ℕ) (body : Code) (bodyCost : ℕ) (ok : Prop) (values : Fin (n+1) → ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (A : readings m l.header = actual)
    (D : readings m (l.header+1) = claimed) (space : Space l w n b h K s (readings pub 0) actual claimed)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = lo.val) (right : readings r 15 = hi.val)
    (keep : ∀ k : Reg, k = 22 ∨ k = 23 → (Code.seq (setup n b h K s) (.seq clear body)).keeps k = true)
    (pass : ∀ t mt, Cleared l b h K s actual (atPair claimed l.d n lo.val hi.val) (readings r 7)
      i lo hi (.ofWords t mt) →
      (∀ x, Protected n h actual (head l n b h K s) x → readings mt x = readings m x) →
      TestRun pub mac body t mt bodyCost ok (fun z => z.reg 7 = readings r 7 ∧
        (∀ j, z.mem (actual+j.val) = values j) ∧
        ∀ x, Protected n h actual (head l n b h K s) x → z.mem x = readings mt x)) :
    TestRun pub mac (.seq (setup n b h K s) (.seq clear body)) r m
      ((setup n b h K s).slots+(4*(n+1)+1+bodyCost)) ok
      (Return h actual (head l n b h K s) (readings r) (readings m) values) := by
  let hd := head l n b h K s
  let claim := atPair claimed l.d n lo.val hi.val
  have bound := bank_le_head l n b h K s
  have hA := space.beforeClaim
  have hB := space.beforeBank
  have endRoom := space.endRoom
  have setupDet : (setup n b h K s).deterministic = true := by
    have hc := strictChecked_deterministic n b h K s
    change ((setup n b h K s).deterministic && _) = true at hc
    exact (Bool.and_eq_true_iff.mp hc).1
  let P := fun z : NatState => z.reg 7 = readings r 7 ∧ (∀ j : Fin (n+1), z.mem (actual+j.val) = values j) ∧
    ∀ x, Protected n h actual hd x → z.mem x = readings m x
  have test : TestRun pub mac (.seq (setup n b h K s) (.seq clear body)) r m
      ((setup n b h K s).slots+(4*(n+1)+1+bodyCost)) (True ∧ True ∧ ok) P := by
    apply ((setup_run pub mac r m l i lo hi b h K s actual claimed loaded A D space h0 h1 axis left right).asTest setupDet).seq
    rintro u mu ⟨ready,keepM⟩
    apply ((clearReady_run pub mac u mu l i lo hi b h K s actual claim (readings r 7) ready
      (by omega) (by omega)).asTest (by decide)).seq
    rintro v mv ⟨clearState,unchanged⟩
    have same (x : ℕ) (hx : Protected n h actual hd x) : readings mv x = readings m x := by
      rcases hx with ⟨out,area⟩
      exact (unchanged x out).trans (keepM x (area.imp_right (fun _ => by omega)))
    apply (pass v mv clearState same).mono le_rfl Iff.rfl
    rintro z ⟨vertex,rows,rest⟩
    exact ⟨vertex,rows,fun x hx => (rest x hx).trans (same x hx)⟩
  apply (keptTest test).mono le_rfl (by simp)
  rintro z ⟨⟨vertex,rows,rest⟩,ret⟩
  exact ⟨vertex,ret 22 (keep 22 (.inl rfl)),ret 23 (keep 23 (.inr rfl)),rows,rest⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedSingleTape
section
/-! # Encoding a singleton row's local bit fields from a chronological tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM

variable {n d len w : ℕ} (D : SingleRowData n d len)

/-- The diagonal singleton loop consumes one private bit at each used slot, while the
off-diagonal loop has only shared loads. -/
theorem localBits_eq (t : Fin (singlePairTrials n d)) :
    D.localBits t = if D.left = D.right then D.bits t else [] := by
  unfold localBits positions
  generalize D.bits t = bs
  by_cases eqn : D.left = D.right <;> simp only [eqn,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,singlePositions]
  all_goals induction bs <;> simp_all only [List.map_nil,List.map_cons,List.flatMap_nil,List.flatMap_cons,
    Position.digit,Digit.choices,List.singleton_append,List.nil_append]

/-- Predicted number of private bits at this trial. -/
def privateWidth (t : Fin (singlePairTrials n d)) :=
  if D.selected t ∧ D.left = D.right then len else 0

/-- Replace only the singleton values at a diagonal grouping pair, by the successive tape bits
of the corresponding label trial. Every off-diagonal source bit is left in place. -/
def withTape (tape : ℕ → Bool) : SingleRowData n d len :=
  let draw (p : Label (n+1) d × Label (n+1) d) (j : Fin len) :=
    if h : D.left = D.right ∧ p.1 D.axis = D.left ∧ p.2 D.axis = D.right then
      let t := (singleOrderedPairs D.axis D.left D.right).symm ⟨p,h.2⟩
      tape (ChoiceTape.offset D.privateWidth t.val + j.val)
    else D.value p j
  {D with value := draw}

/-- Original values are retained on every crossing singleton and every label pair outside
the visited diagonal row. -/
theorem withTape_exterior (tape : ℕ → Bool) (p : Label (n+1) d × Label (n+1) d)
    (outside : ¬(D.left = D.right ∧ p.1 D.axis = D.left ∧ p.2 D.axis = D.right)) :
    (D.withTape tape).value p = D.value p := by
  funext j
  simp only [withTape,outside,dite_false]

/-- The recovered fields give the specified consecutive bit slice at a selected diagonal trial. -/
theorem withTape_diagonal (tape : ℕ → Bool) (same : D.left = D.right) (t : Fin (singlePairTrials n d)) :
    (D.withTape tape).bits t = ChoiceTape.segment tape (ChoiceTape.offset D.privateWidth t.val) len := by
  let p := (singleOrderedPairs D.axis D.left D.right) t
  have yes : D.left = D.right ∧ p.val.1 D.axis = D.left ∧ p.val.2 D.axis = D.right := ⟨same,p.property⟩
  have back : (singleOrderedPairs D.axis D.left D.right).symm ⟨p.val,yes.2⟩ = t := Equiv.symm_apply_apply ..
  apply List.ext_getElem (by simp [bits,ChoiceTape.segment])
  intro j hj _
  simp only [bits,List.getElem_ofFn]
  change (D.withTape tape).value p.val _ = _
  simp only [withTape,dite_eq_left yes,back,ChoiceTape.segment,List.getElem_map,List.getElem_range',Nat.one_mul]

/-- The starting crossing address does not depend on private diagonal singleton values. -/
theorem withTape_cursor (tape : ℕ → Bool) (m : Memory w) (k : ℕ) :
    ((D.withTape tape).before m k).1 = (D.before m k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < singlePairTrials n d
    · let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
      by_cases yes : D.selected t
      · rw [(D.withTape tape).before_visit m t yes,D.before_visit m t yes]
        exact congrArg (· + D.crossWords) ih
      · rw [(D.withTape tape).before_skip m t yes,D.before_skip m t yes]
        exact ih
    · simpa only [before,hk,dite_false] using ih

/-- The guessed singleton values can be replaced while retaining every routed-source requirement. -/
theorem prepared_withTape {src : Set ℕ} (tape : ℕ → Bool) (m : Memory w) (ready : D.PreparedRow src m) :
    (D.withTape tape).PreparedRow src m := by
  intro t ok
  rw [D.withTape_cursor]
  apply (ready t ok).of_routed
  change (singlePositions (decide (D.left=D.right)) (D.bits t)).map Position.routed =
    (singlePositions (decide (D.left=D.right)) ((D.withTape tape).bits t)).map Position.routed
  by_cases same : D.left = D.right
  · simp [same,singlePositions,bits,Function.comp_def,Position.routed]
  · have keep := D.withTape_exterior tape (D.pair t) (by simp [same])
    change _ = (singlePositions _ (List.ofFn ((D.withTape tape).value (D.pair t)))).map _
    rw [keep]
    rfl

/-- The full native row consumes exactly the initial slice predicted by its fixed trial widths. -/
theorem withTape_choices (tape : ℕ → Bool) :
    rowChoices (D.withTape tape).selected (D.withTape tape).localBits =
      ChoiceTape.segment tape 0 (ChoiceTape.offset D.privateWidth (singlePairTrials n d)) := by
  apply ChoiceTape.row_segment
  intro t
  change (if D.selected t then (D.withTape tape).localBits t else []) = _
  by_cases valid : D.selected t <;> by_cases same : D.left = D.right
  · rw [ite_eq_left valid,localBits_eq,ite_eq_left (show (D.withTape tape).left = (D.withTape tape).right from same),D.withTape_diagonal tape same t]
    simp [privateWidth,same,valid]
  · rw [ite_eq_left valid,localBits_eq,ite_eq_right (show (D.withTape tape).left ≠ (D.withTape tape).right from same)]
    simp [privateWidth,same,ChoiceTape.segment]
  all_goals simp [valid,privateWidth,ChoiceTape.segment]

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedSingleRowInverse
section
/-! # Recovering every singleton-row return from its actual private bit tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM

variable {w n d len : ℕ} (D : SingleRowData n d len)

/-- All fetched singleton-row instructions, including the symbolic candidate guard, have
the ordinary native opcode tag. -/
theorem native_tags (n : ℕ) : ∀ pc, (rowLoop (singleCandidate n) scatterSingle).program.tag pc = .native := by
  apply Code.program_tag_native
  have cand := (singleCandidate n).nativeOnly_of_unsigned (singleCandidate_frame n).1
  have body : scatterSingle.nativeOnly = true := by decide
  simp only [rowLoop,Code.nativeOnly,cand,body,Bool.and_self]

/-- On every returning singleton row, zero-extension of its actual chronological choice word
reconstructs the selected diagonal bits. This yields the exact memory, cursors, private-choice
sequence, event signs and tick bound, retaining all original crossing and off-row values. -/
theorem recover (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (initial : Bank w) (m₀ : Memory w) (entry : D.Entry initial)
    (prepared : D.PreparedRow src m₀) (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m₀ ((pub 0).val+56) = d^(n+1)) (bankAt : readings m₀ ((pub 0).val+88) = D.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : d^(n+1)*d^(n+1) ≤ 2^w)
    (allocation : D.bank+d^(n+1)*d^(n+1)*len < 2^w)
    {es t mt} (run : Runs pub mac (rowLoop (singleCandidate n) scatterSingle) initial m₀ es t mt) :
    let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
    TraceOK es (rowChoices E.selected E.localBits) es.length ∧
      traceCost es ≤ (∑ t : Fin (singlePairTrials n d), (6*n+17+3 + if D.selected t then startSingle.slots+5*len+2 else 1))+1 ∧
      E.At initial m₀ (singlePairTrials n d) t mt := by
  intro E
  let bs := es.flatMap TeamRAM.Event.choices
  let tape := ChoiceTape.extend bs
  have start : E.Entry initial := ⟨entry.zero,entry.one,entry.radix,entry.tails,entry.place,entry.left,
    entry.right,entry.start,entry.bound,entry.width,entry.selector,entry.crossing⟩
  obtain ⟨fs,y,my,canon,tr,cost,state⟩ := E.scatterRow_run pub mac src initial m₀ start
    (D.prepared_withTape tape m₀ prepared) frameZ frameBank zAt bankAt frameFit keys allocation
  obtain ⟨a,a',compat⟩ := ChoiceTape.compatible bs (ChoiceTape.offset D.privateWidth (singlePairTrials n d))
  have agree := (congrArg (· ++ a) (tr.2.1.trans (D.withTape_choices tape))).trans compat
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (native_tags n) canon run agree
  exact ⟨tr,cost,state⟩

/-- Equal actual private bits determine a unique chronological singleton-row return. -/
theorem unique {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r m es t mt fs y my}
    (first : Runs pub mac (rowLoop (singleCandidate n) scatterSingle) r m es t mt)
    (second : Runs pub mac (rowLoop (singleCandidate n) scatterSingle) r m fs y my)
    (eqn : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = y ∧ mt = my :=
  unique_returns (native_tags n) first second (tail := []) (tail' := []) (by simpa using eqn)

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedStageInverse
section
/-! # Converse and trace uniqueness for the complete oriented singleton stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Cube.Scatter Owned Cube.Physical.Owned

/-- The entire addressed setup and singleton row have native tags. -/
theorem singleStage_nativeOnly (n : ℕ) : (singleStage n).nativeOnly = true := by
  have setup : OwnedRowSetup.single.nativeOnly = true := by decide
  have candidate := (singleCandidate n).nativeOnly_of_unsigned (singleCandidate_frame n).1
  have body : scatterSingle.nativeOnly = true := by decide
  simp only [singleStage,rowLoop,Code.nativeOnly,setup,candidate,body,Bool.and_self]

/-- All PCs of the two successive setup and scatter stages, including both label swaps, are native. -/
theorem doubleStage_native (n : ℕ) : ∀ pc, (doubleStage n).program.tag pc = .native := by
  apply Code.program_tag_native
  have swap : OwnedRowSetup.swap.nativeOnly = true := by decide
  simp only [doubleStage,Code.nativeOnly,singleStage_nativeOnly,swap,Bool.and_self]

/-- Every return from the complete addressed singleton stage, including its frame reads, is
the physical scatter of the reconstructed diagonal values on that exact chronological tape. -/
theorem singleStage_recover {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (D : SingleRowData n l.d (l.blocks*l.bc)) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (entry : Entry D.axis D.left D.right r)
    (sel : r 36 = word w D.selector) (cross : r 37 = word w D.crossing)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (prepared : D.PreparedRow src m) (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = D.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : l.d^(n+1)*l.d^(n+1) ≤ 2^w)
    (allocation : D.bank+l.d^(n+1)*l.d^(n+1)*(l.blocks*l.bc) < 2^w)
    {es t mt} (run : Runs pub mac (singleStage n) r m es t mt) :
    let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
    let out := E.before m (singlePairTrials n l.d)
    TraceOK es (rowChoices E.selected E.localBits) es.length ∧ traceCost es ≤ singleStageCost D ∧
      Keeps r t ∧ t 36 = word w D.selector ∧ t 37 = word w out.1 ∧ mt = out.2 := by
  intro E out
  let bs := es.flatMap TeamRAM.Event.choices
  let tape := ChoiceTape.extend bs
  obtain ⟨fs,y,my,canon,tr,cost,state⟩ := singleStage_run pub mac l E src r m entry sel cross loaded fit
    (D.prepared_withTape tape m prepared) frameZ frameBank zAt bankAt frameFit keys allocation
  obtain ⟨a,a',compat⟩ := ChoiceTape.compatible bs (ChoiceTape.offset D.privateWidth (singlePairTrials n l.d))
  have agree := (congrArg (· ++ a) (tr.2.1.trans (D.withTape_choices tape))).trans compat
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns ((singleStage n).program_tag_native (singleStage_nativeOnly n)) canon run agree
  exact ⟨tr,cost,state⟩

/-- Between distinct groups all singleton words are loaded from the shared crossing list. -/
theorem strictChoices {n d len : ℕ} (D : SingleRowData n d len) (strict : D.left ≠ D.right) :
    rowChoices D.selected D.localBits = [] := by
  have empty (t) : D.localBits t = [] := by rw [D.localBits_eq,ite_eq_right strict]
  simp [rowChoices,empty]

/-- If the two addressed passes run at opposite orientations of a strict row, the forward
image also characterizes every returning path. All loads, stores, old words and the restored
control bank agree with the prescribed, choice-free execution. -/
theorem strict_double_return {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {l : OwnedRowSetup.Layout}
    (first second : SingleRowData n l.d (l.blocks*l.bc))
    (strictA : first.left ≠ first.right) (strictB : second.left ≠ second.right)
    {cost : ℕ} {Q : Bank w → Memory w → Prop}
    (forward : TraceRun pub mac (doubleStage n) r m
      (rowChoices first.selected first.localBits ++ rowChoices second.selected second.localBits) cost Q)
    {es t mt} (run : Runs pub mac (doubleStage n) r m es t mt) :
    TraceOK es [] es.length ∧ traceCost es ≤ cost ∧ Q t mt := by
  rw [strictChoices first strictA,strictChoices second strictB] at forward
  obtain ⟨fs,y,my,canon,tr,budget,post⟩ := forward
  have empty : fs.flatMap TeamRAM.Event.choices = [] := tr.2.1
  have agree : fs.flatMap TeamRAM.Event.choices ++ es.flatMap TeamRAM.Event.choices =
      es.flatMap TeamRAM.Event.choices ++ [] := by rw [empty]; simp
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (doubleStage_native n) canon run agree
  exact ⟨tr,budget,post⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end
