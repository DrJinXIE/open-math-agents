-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0330x0
import OAI.Fused.B0315x3
import OAI.Fused.B0327x0
import OAI.Fused.B0251x0
import OAI.Fused.B0330x1b
import OAI.Fused.B0270x6
import OAI.Fused.B0327x1
import OAI.Fused.B0327x2
import OAI.Fused.B0272x0
import OAI.Fused.B0307x2
import OAI.Computability.BorderVNP.CubePhysicalOperandLedger
import OAI.Fused.B0313
import OAI.Fused.B0222

-- SOURCE OAI.Computability.BorderVNP.CoverDeckShiftBank
section
/-!
# Updating the bin counts after choosing a product-deck translation

The address multipliers compute the left-translated tile keys once. Every
relative bin then reads its candidate counts at these keys and adds them to
its previous counts at the original tiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedHistogram ParseBatchSort PackedDeckScore VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

private abbrev Tiles (q l : ℕ) := Fin q → Deck l
private abbrev Raw (B : Type*) (q l w : ℕ) := CountBits B q l w ⊕ Fin (keyWidth q l)
private abbrev Mid (B : Type*) (q l w : ℕ) := CountBits B q l w ⊕ (Tiles q l × Fin (keyWidth q l))

private def candidate {B : Type*} {q l w : ℕ} (b : B) (g : Tiles q l) (j : Fin w) :
    Expr (Mid B q l w) := .input (.inl (true,b,g,j))

private def request {B : Type*} {q l w : ℕ} (g : Tiles q l) (j : Fin (keyWidth q l)) :
    Expr (Mid B q l w) := .input (.inr (g,j))

private noncomputable def reader {B : Type*} [Fintype B] (q l w : ℕ) (b : B) :
    Frame (Mid B q l w) (Tiles q l × Fin w) :=
  PackedLookup.lookup (layout (Tiles q l) (Tiles q l)) (productKey q l) (candidate b) request

private theorem reader_size {B : Type*} [Fintype B] (q l w : ℕ) (b : B) :
    (reader q l w b).size ≤ queryCost (batchBits (Tiles q l) (Tiles q l)) (keyWidth q l) w := by
  apply (queries_size _ _ _ _ 1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)).trans
  simp [queryCost,batchBits]

private theorem add_mod {σ : Type*} {w : ℕ} (x : σ → Bool) (a b : Fin w → Expr σ) :
    wordValue x (addWord a b) = (wordValue x a + wordValue x b) % 2^w := by
  have h := sumWord_value_carry x false a b
  simp only [Bool.toNat_false,Nat.add_zero] at h
  rw [← h,Nat.mul_comm _ (2^w),Nat.mul_add_mod]
  exact (Nat.mod_eq_of_lt (value_lt _)).symm

private noncomputable def rawCost (B : Type*) [Fintype B] (q l w C e : ℕ) :=
  let V := Fintype.card (Tiles q l)
  (1+(V*q)*(3*width l+C*(l+1)^e)) +
    (1+Fintype.card B * queryCost (batchBits (Tiles q l) (Tiles q l)) (keyWidth q l) w) +
    (Fintype.card B*(V*w))*(16*w+22)

private theorem raw_frames :
    ∃ C e : ℕ, ∀ (B : Type*) [Fintype B] (q l w : ℕ),
      ∃ f : Frame (Raw B q l w) (B × Tiles q l × Fin w),
        f.size ≤ rawCost B q l w C e ∧
        ∀ (z : CountBits B q l w → Bool) (h : Tiles q l) (b : B) (g : Tiles q l),
          value (fun j => f.eval (Sum.elim z (keyWord q l h)) (b,g,j)) =
            (physicalCount z false b g + physicalCount z true b (h*g)) % 2^w := by
  obtain ⟨C,e,translate⟩ := translationKeys_frames
  refine ⟨C,e,?_⟩
  intro B inst q l w
  obtain ⟨keys,hkeys,evalKeys⟩ := translate q l 1
  let lift : Frame (Raw B q l w) (Fin 1 × Fin (keyWidth q l)) := Frame.initial (fun p => .inr p.2)
  let shifted := (keys.subst lift).select (fun p : Tiles q l × Fin (keyWidth q l) => (0,p))
  let start : Frame (Raw B q l w) (Mid B q l w) := Crossing.parallelFrame (Frame.initial Sum.inl) shifted
  obtain ⟨reads,hs,he⟩ := Crossing.exists_parallelFrames
    (out := fun _ : B => Tiles q l × Fin w) (reader q l w)
  let bank := reads.withInput.subst start
  let old (b : B) (g : Tiles q l) (j : Fin w) : Expr (Mid B q l w ⊕ (Σ _ : B, Tiles q l × Fin w)) :=
    .input (.inl (.inl (false,b,g,j)))
  let moved (b : B) (g : Tiles q l) (j : Fin w) : Expr (Mid B q l w ⊕ (Σ _ : B, Tiles q l × Fin w)) :=
    .input (.inr ⟨b,(g,j)⟩)
  let sums (p : B × Tiles q l × Fin w) := addWord (old p.1 p.2.1) (moved p.1 p.2.1) p.2.2
  refine ⟨bank.step sums,?_,?_⟩
  · have hstart : start.size ≤ 1+(Fintype.card (Tiles q l)*q)*(3*width l+C*(l+1)^e) := by
      simpa [start,shifted,lift] using hkeys
    have hr := Finset.sum_le_sum (s := (Finset.univ : Finset B)) (fun b _ => reader_size q l w b)
    have hreads : reads.size ≤ 1+Fintype.card B * queryCost (batchBits (Tiles q l) (Tiles q l)) (keyWidth q l) w := by
      simpa using hs.trans (Nat.add_le_add_left hr 1)
    have hb := Nat.add_le_add hstart hreads
    rw [show start.size+reads.size = bank.size by simp [bank]] at hb
    have hadd := Frame.step_size_le bank sums (16*w+22) (fun p =>
      sumWord_size_le false (old p.1 p.2.1) (moved p.1 p.2.1) 1 (fun _ => le_rfl) (fun _ => le_rfl) p.2.2)
    simpa [rawCost,Fintype.card_prod] using hadd.trans (Nat.add_le_add_right hb _)
  · intro z h b g
    let x : Raw B q l w → Bool := Sum.elim z (keyWord q l h)
    let y : Mid B q l w → Bool := Sum.elim z (fun p => keyWord q l (h*p.1) p.2)
    have hl : lift.eval x = fun p => keyWord q l h p.2 := by
      funext i; exact Frame.initial_eval _ _ _
    have hstart : start.eval x = y := by
      funext p
      rcases p with a | ⟨v,j⟩
      · simp [start,x,y]
      · simpa only [start,Crossing.parallelFrame_eval_inr,shifted,Frame.select_eval,Frame.subst_eval,hl,y,
          Sum.elim_inr] using evalKeys (fun _ => h) 0 v j
    have hread (v : Tiles q l) (j : Fin w) : (reader q l w b).eval y (v,j) = z (true,b,h*v,j) :=
      PackedLookup.lookup_bits (layout (Tiles q l) (Tiles q l)) (productKey q l) (candidate b)
        request y v (h*v) rfl j
    have ha : wordValue (bank.eval x) (old b g) = physicalCount z false b g := by
      apply congrArg value
      funext j
      simp [bank,old,hstart,y,StatementCircuit.Expr.eval]
    have hb : wordValue (bank.eval x) (moved b g) = physicalCount z true b (h*g) := by
      apply congrArg value
      funext j
      simp only [bank,moved,StatementCircuit.Expr.eval,Frame.subst_eval,hstart,Frame.withInput_eval_inr,
        he,hread]
    change value (fun j => (bank.step sums).eval x (b,g,j)) = _
    simp only [Frame.step_eval]
    exact (add_mod (bank.eval x) (old b g) (moved b g)).trans (by rw [ha,hb])

private theorem rawCost_uniform (B : Type*) [Fintype B] (q C e : ℕ) :
    ∃ D p : ℕ, ∀ l w : ℕ, rawCost B q l w C e ≤ Fintype.card (Tiles q l)*D*(l+w+1)^p := by
  let A := 180*q+2
  let b := Fintype.card B
  let p := e+3
  let D := 2 + q*(90+C) + b*600*A^3 + b*38
  refine ⟨D,p,?_⟩
  intro l w
  let V := Fintype.card (Tiles q l)
  let S := l+w+1
  let k := keyWidth q l
  let T := batchBits (Tiles q l) (Tiles q l)
  let P := S^p
  have hv : 1 ≤ V := Fintype.card_pos
  have hS : 1 ≤ S := Nat.succ_pos _
  have hP (i : ℕ) (hi : i ≤ p) : S^i ≤ P := Nat.pow_le_pow_right hS hi
  have hSP : S ≤ P := by simpa only [pow_one] using hP 1 (by dsimp [p]; omega)
  have hVP : 1 ≤ V*P := Nat.mul_pos hv (hS.trans hSP)
  have hk : k ≤ (90*q)*S := by
    change q*(30*(l+1)*3) ≤ _
    calc
      _ = (90*q)*(l+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by dsimp [S]; omega)
  have hV : V ≤ 2^k := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (productKey q l).injective
  have hT : T ≤ k+1 := by
    apply Nat.clog_le_of_le_pow
    change V+V ≤ _
    rw [pow_succ]; omega
  have hpad : 2^T ≤ 4*V := by
    have h := (layout_size (Tiles q l) (Tiles q l) (Nat.add_pos_left hv _)).le
    change 2^T ≤ 2*(V+V) at h
    omega
  have hW : w+1 ≤ S := by dsimp [S]; omega
  have hwidth : T+k+w+1 ≤ A*S := by
    have he : A*S = 2*((90*q)*S)+2*S := by unfold A; ring
    omega
  have hq : queryCost T k w ≤ (4*V)*(150*(A^3*P)) := by
    apply (queryCost_le ..).trans
    gcongr
    exact (Nat.pow_le_pow_left hwidth 3).trans ((mul_pow ..).trans_le
      (Nat.mul_le_mul_left _ (hP 3 (by dsimp [p]; omega))))
  have hw : width l ≤ 30*P := Nat.mul_le_mul_left _ ((show l+1 ≤ S by dsimp [S]; omega).trans hSP)
  have hc : (l+1)^e ≤ P := (Nat.pow_le_pow_left (show l+1 ≤ S by dsimp [S]; omega) e).trans
    (hP e (by dsimp [p]; omega))
  have ha : w*(16*w+22) ≤ 38*P := by
    calc
      _ ≤ S*(16*S+22*S) := by gcongr <;> omega
      _ = 38*S^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hP 2 (by dsimp [p]; omega))
  unfold rawCost
  change 1+(V*q)*(3*width l+C*(l+1)^e)+(1+b*queryCost T k w)+(b*(V*w))*(16*w+22) ≤ _
  calc
    _ = 1+(V*q)*(3*width l+C*(l+1)^e)+(1+b*queryCost T k w)+(b*V)*(w*(16*w+22)) := by ring
    _ ≤ V*P+(V*q)*(3*(30*P)+C*P)+(V*P+b*((4*V)*(150*(A^3*P))))+(b*V)*(38*P) := by gcongr
    _ = V*D*P := by unfold D; ring

/-- Apply the selected left translation to all candidate bins and add the
previous bin counts at the original tiles. The bit-level update computes the
sum modulo its width for arbitrary inputs, and its gates cost one full-cover
volume times a polynomial in depth and bit width. -/
theorem shiftBank_frames (B : Type*) [Fintype B] (q : ℕ) :
    ∃ D p : ℕ, ∀ l w : ℕ, ∃ f :
      Frame (CountBits B q l w ⊕ Fin (keyWidth q l)) (B × (Fin q → Deck l) × Fin w),
      f.size ≤ Fintype.card (Fin q → Deck l) * D * (l+w+1)^p ∧
      ∀ (z : CountBits B q l w → Bool) (h : Fin q → Deck l) (b : B) (g : Fin q → Deck l),
        value (fun j => f.eval (Sum.elim z (keyWord q l h)) (b,g,j)) =
          (physicalCount z false b g + physicalCount z true b (h*g)) % 2^w := by
  obtain ⟨C,e,make⟩ := raw_frames
  obtain ⟨D,p,bound⟩ := rawCost_uniform B q C e
  refine ⟨D,p,?_⟩
  intro l w
  obtain ⟨f,hf,he⟩ := make B q l w
  exact ⟨f,hf.trans (bound l w),he⟩

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomBundleHeader
section
/-! # Physical geometry operands for the bottom-bundle sidecar scanner

The delivered metadata address comes from the completed private placement and
the destination cell's receive-bank pointer. The work base comes from the
canonical allocation at the retained original vertex. These addresses have
different origins and both enter the weighted-source scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellAddresses RoutingISA Diagonal.ExternalSew

/-- The six public scalar fields consumed once per original site and bottom bundle. -/
structure BundleHeader where
  /-- Absolute RAM address of the delivered opaque private metadata. -/
  siteSlot : ℕ
  /-- Number of copies represented by this one-copy private description. -/
  copies : ℕ
  /-- Cell-local bank address of the first bit in the original box. -/
  boxBase : ℕ
  /-- Distance between the starts of consecutive copies. -/
  stride : ℕ
  /-- Reserved report lanes per copy. -/
  cap : ℕ
  /-- First report lane relative to the start of a copy. -/
  orig : ℕ
  deriving DecidableEq

/-- The actual six-word row, prior to stable grouping by its final owner. -/
def BundleHeader.words (r : BundleHeader) : List ℕ :=
  [r.siteSlot,r.copies,r.boxBase,r.stride,r.cap,r.orig]

/-- The native report writer's input frame for this bundle. Only the decoded
sidecar buffer and the current output cursors are supplied by the caller. -/
def BundleHeader.writer (r : BundleHeader) (side useStart dst previousRows : ℕ) : Writer.Frame :=
  ⟨r.orig,side,r.copies,useStart,r.boxBase,r.stride,r.cap,dst,previousRows⟩

/-- Fields obtained by loading the completed private placement table and receive-bank
directory. The original box starts at offset zero in its retained site's work prefix. -/
def rawHeader (mem : ℕ → ℕ) (raw receive j copies siteBase capFine incoming capReport : ℕ) : BundleHeader :=
  let owner := mem (raw+2*j)
  let recvBase := mem (receive+2*owner+1)
  let orig := capFine+incoming
  ⟨recvBase+mem (raw+2*j+1),copies,siteBase,bottomStride orig capReport,capReport,orig⟩

/-- The slot read by the outer program is the true byte address of this delivered
site, after all supplied bits, reserved report capacity, and preceding descriptions. -/
theorem raw_slot (l : PrivatePlacement.Layout) {w : ℕ} (before after : ℕ → ℕ)
    (img : l.Image before l.entries after) (fit : l.Fits w before) (receive : ℕ) (j : Fin l.entries)
    (b base capFine incoming capReport : ℕ) :
    (rawHeader after l.raw receive j.val b base capFine incoming capReport).siteSlot =
      after (receive+2*l.owner before j.val+1) +
        (before (l.supplied+l.owner before j.val)+l.gap+
          PrivatePlacement.prefixCounts (l.owner before) l.desc j.val (l.owner before j.val)) := by
  unfold rawHeader
  rw [img.owner_eq fit j.isLt,img.slots j.val j.isLt]

open ParseBatchSort CellAddressCircuit CellAddressPhysical CellAddressViews
variable {D s m n C d k w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {N M : Network D P bits} (retain : Retains N M)
variable (cell : M.Site → Fin C) (aux : M.Site → ℕ)
variable (siteID : M.Site ↪ Fin s) (edgeID : M.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- Direct six-word source for an original host in a genuine retained-site history.
The source takes its staging base from the computed final allocation column. -/
noncomputable def geometryHeader (l : PrivatePlacement.Layout) (after : ℕ → ℕ) (receive : ℕ)
    (origin : Fin l.entries → N.Site) (j : Fin l.entries) (b capFine incoming capReport : ℕ) :
    BundleHeader :=
  rawHeader after l.raw receive j.val b
    (value fun k => (CellAddressViews.frame F).eval x (.inr (.inl (siteID (retain.site (origin j)))),k))
    capFine incoming capReport

/-- The geometry source binds the one-copy box to its precise retained site's
canonical local offset in the owning final cell. -/
theorem geometry_base (h : CellAddressPhysical.Represents M cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize M cell c + siteSize M cell c aux + suppliedSize M cell c < 2^w)
    (l : PrivatePlacement.Layout) (after : ℕ → ℕ) (receive : ℕ) (origin : Fin l.entries → N.Site)
    (j : Fin l.entries) (b capFine incoming capReport : ℕ) :
    (geometryHeader retain siteID F (x := x) l after receive origin j b capFine incoming capReport).boxBase =
      siteBase M cell (cell (retain.site (origin j))) siteID aux ⟨retain.site (origin j),rfl⟩ :=
  CellAddressViews.site_value M cell aux siteID edgeID portID F h fit _

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomReportCursors
section
/-! # The weighted-source cursor across a cell's ordered bottom bundles

The cursor advances only by a bundle's actual weighted count times its copy
count. The native equality-row scan and the private evaluator consequently
use the same report bit for every source occurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

/-- Exactly one equality for each element of the private weighted list. -/
@[simp] theorem links_length (base stride copies cursor : ℕ) (ps : List (Port × ℕ)) :
    (links base stride copies cursor ps).length = ps.length := by
  induction ps generalizing cursor with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨p,r⟩; simp [links,ih]

/-- Address of the actual use flag at a row's implicit sidecar rank. -/
theorem links_at (base stride copies cursor : ℕ) (ps : List (Port × ℕ)) (i : Fin ps.length) :
    (links base stride copies cursor ps)[i.val]'(by simp) =
      .equal copies 1 (stagedPort base stride ps[i.val].2) (usePort (cursor+i.val*copies)) := by
  induction ps generalizing cursor with
  | nil => exact i.elim0
  | cons p ps ih =>
    rcases p with ⟨p,r⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [links]
    · simp only [links,Fin.val_succ,List.getElem_cons_succ,ih (cursor+copies) j,Nat.succ_mul]
      congr 2
      omega

private theorem rows_range (f : Writer.Frame) (rel : ℕ → ℕ) (n : ℕ) :
    f.rows rel n = (List.range n).map (fun i => f.equalRow i (rel i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Writer.Frame.rows,List.range_succ,ih]

/-- Native scalar packet rows are exactly the typed constraints, with the
third field of each decoded immutable sidecar row used as a relative lane. -/
theorem writer_reportRows (f : Writer.Frame) (fs : List Factor) (rel : ℕ → ℕ)
    (hs : f.stride = bottomStride f.orig f.cap)
    (hrel : ∀ i : Fin (positions f.orig fs).length, rel i.val = (positions f.orig fs)[i.val].stagedReportRel) :
    f.rows rel (count fs) ++ [f.zeroRow (count fs)] = reportRows f.base f.orig f.cap f.copies f.useStart fs := by
  unfold reportRows
  congr 1
  · rw [rows_range]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hi' : i < (sidecar f.orig fs).length := by simpa using hj
      have hk : i < (positions f.orig fs).length := by simpa using hi'
      rw [links_at f.base (bottomStride f.orig f.cap) f.copies f.useStart (sidecar f.orig fs) ⟨i,hi'⟩]
      simp only [List.getElem_map,List.getElem_range,Writer.Frame.equalRow,hs,hrel ⟨i,hk⟩,
        positions,List.getElem_map]
  · simp only [Writer.Frame.zeroRow,padding,hs]

/-- One owned bundle, with its true private immutable source factor list. -/
structure Bundle where
  /-- Public geometry operands read from the six-word array. -/
  header : BundleHeader
  /-- Real one-copy fine factors before staging. -/
  factors : List Factor

/-- The actual report section consumes one bit per expanded weighted source. -/
def Bundle.useBits (s : Bundle) := count s.factors * s.header.copies

/-- Advance past the weighted positions of all preceding bundles in this cell. -/
def nextCursor (start : ℕ) (ss : List Bundle) : ℕ := start+(ss.map Bundle.useBits).sum

/-- Successive stable sublists use adjacent intervals in the use-guess suffix. -/
theorem nextCursor_append (start : ℕ) (xs ys : List Bundle) :
    nextCursor start (xs++ys) = nextCursor (nextCursor start xs) ys := by
  simp [nextCursor,Nat.add_assoc]

/-- A single box consumes precisely its true sidecar count times its multiplicity. -/
theorem nextCursor_cons (start : ℕ) (x : Bundle) (xs : List Bundle) :
    nextCursor start (x::xs) = nextCursor (start+x.useBits) xs := by simp [nextCursor,Nat.add_assoc]

/-- Supplemental records accumulated in the order of the cell's actual bottom sites. -/
def supplements : ℕ → List Bundle → List Record
  | _, [] => []
  | start, x :: xs =>
    reportRows x.header.boxBase x.header.orig x.header.cap x.header.copies start x.factors ++
      supplements (start+x.useBits) xs

/-- Every later bundle begins precisely after all previous expanded weighted uses. -/
theorem supplements_append (start : ℕ) (xs ys : List Bundle) :
    supplements start (xs++ys) = supplements start xs ++ supplements (nextCursor start xs) ys := by
  induction xs generalizing start with
  | nil => simp [supplements,nextCursor]
  | cons x xs ih => simp only [List.cons_append,supplements,ih,nextCursor_cons,List.append_assoc]

/-- The native row count charges one equality per weighted source and one zero suffix
per bottom description; the copy count stays inside a strided record. -/
theorem supplements_length (start : ℕ) (xs : List Bundle) :
    (supplements start xs).length = (xs.map (fun x => count x.factors)).sum+xs.length := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    simp only [supplements,reportRows,List.length_append,links_length,sidecar_length,
      List.length_cons,List.length_nil,List.map_cons,List.sum_cons,ih]
    omega

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleDirectoryISA
section
/-! # Compacting the live sorted six-word bundle directory

The stable geometry sort returns a payload array and an inverse-rank array.
Two ranks give the exact sorted interval for every global cell. This fixed
assembly fragment copies just those intervals, writes the first and past
bundle ordinals, and advances through empty cells as well.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

/-- Global frame and the four distinct directory allocations. -/
structure Layout where
  /-- Global ABI frame base. -/
  frame : ℕ
  /-- Address in global frame slot 92 of the 22-word tally-control table. -/
  control : ℕ
  /-- Number of final cells, in frame slot 15. -/
  cells : ℕ
  /-- Number of original retained bundles, in frame slot 66. -/
  bundles : ℕ
  /-- First/past ordinal output array in control word 18. -/
  ranges : ℕ
  /-- Compacted six-word rows in control word 19. -/
  output : ℕ
  /-- Sorted payload bank in control word 20. -/
  payload : ℕ
  /-- Inverse-rank bank in control word 21. -/
  rank : ℕ

/-- The stop markers occur after the start markers and all six-word input rows. -/
def Layout.stopRank (l : Layout) := l.rank+l.cells+6*l.bundles

/-- Absolute addresses of the first and one-past-last actual source words of a cell. -/
def Layout.start (l : Layout) (m : ℕ → ℕ) (c : ℕ) := l.payload+m (l.rank+c)+1

/-- Absolute address of the right marker. -/
def Layout.stop (l : Layout) (m : ℕ → ℕ) (c : ℕ) := l.payload+m (l.stopRank+c)

/-- Read one fixed field of the tally-control directory. -/
private def controlField (dst : Reg) (k : Word 8) : Code :=
  .block [.constant 63 k,.binary .add 62 60 63,.load dst 62]

/-- Load C, N, both input banks, both output banks, and the scalar constants. -/
def setup : Code := .block [readFrame 31 62 63 15,readFrame 34 62 63 66,
  readFrame 60 62 63 92,controlField 35 18,controlField 36 19,
  controlField 32 20,controlField 33 21,.constant 37 6,.binary .mul 34 37 34,
  .binary .add 34 31 34,.binary .add 34 33 34,.copy 52 36,.constant 38 0,.constant 39 0,
  .constant 63 1]

/-- Read the two ranks and skip the left marker to obtain a half-open copy range. -/
def openSection : Code := .block [.binary .add 40 33 38,.load 40 40,
  .binary .add 41 34 38,.load 41 41,.binary .add 50 32 40,.binary .add 50 50 63,
  .binary .add 51 32 41]

/-- Write bundle ordinals (one per six scalar words), then advance to the next cell. -/
def closeSection : Code := .block [.store 35 39,.binary .add 35 35 63,
  .binary .sub 39 52 36,.binary .div 39 39 37,.store 35 39,
  .binary .add 35 35 63,.binary .add 38 38 63]

/-- Both pointer words are written even if the selected range is empty. -/
def cellStep : Code := .block [openSection,copySection,closeSection]

/-- Length-independent native compaction after the marked sort's physical return. -/
def program : Code := .seq setup (.whileLt 38 31 cellStep)

/-- Header values read from the actual shared frame. -/
def Layout.loaded (l : Layout) (frameBase : ℕ) (m : ℕ → ℕ) : Prop :=
  frameBase = l.frame ∧ m (l.frame+15) = l.cells ∧ m (l.frame+66) = l.bundles ∧
  m (l.frame+92) = l.control ∧ m (l.control+18) = l.ranges ∧ m (l.control+19) = l.output ∧
  m (l.control+20) = l.payload ∧ m (l.control+21) = l.rank

/-- Half-open disjoint allocations; either physical address order is allowed. -/
def apart (a len b size : ℕ) : Prop := a+len ≤ b ∨ b+size ≤ a

/-- End pointers and all addresses used by the native fragment fit the hardware word width. -/
structure Layout.Fits (l : Layout) (w width : ℕ) : Prop where
  /-- The last scalar in the global frame header can be addressed. -/
  frameEnd : l.frame+92 < 2^w
  /-- The last control word can be addressed. -/
  controlEnd : l.control+21 < 2^w
  /-- Capacity of each of the two stable sort banks. -/
  markers : l.cells+6*l.bundles+l.cells ≤ width
  /-- The one-past pointer of the sorted payload bank fits. -/
  payloadEnd : l.payload+width < 2^w
  /-- The one-past pointer of the inverse-rank bank fits. -/
  rankEnd : l.rank+width < 2^w
  /-- The two-word cell range pointer fits, including at termination. -/
  rangesEnd : l.ranges+2*l.cells < 2^w
  /-- The six-word bundle pointer fits, including at termination. -/
  outputEnd : l.output+6*l.bundles < 2^w
  /-- Range words and bundle fields occupy separate banks. -/
  rangesOutput : apart l.ranges (2*l.cells) l.output (6*l.bundles)
  /-- Range writes preserve all live rank words. -/
  rangesRank : apart l.ranges (2*l.cells) l.rank width
  /-- Range writes preserve the sorted source words. -/
  rangesPayload : apart l.ranges (2*l.cells) l.payload width
  /-- Bundle writes preserve the inverse-rank bank. -/
  outputRank : apart l.output (6*l.bundles) l.rank width
  /-- Bundle writes preserve the sorted payload bank. -/
  outputPayload : apart l.output (6*l.bundles) l.payload width

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportModel
section
/-! # Compact cells, their chronological report bits and the emitted operand order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM TallySidecar DiagonalTallyMaterialize
open Packing.BottomReports

/-- Addresses and fixed field dimensions supplied to the owner's traversal. -/
structure ReportLayout where
  /-- Public frame address. -/
  frame : ℕ
  /-- Frame-92 control subdirectory. -/
  control : ℕ
  /-- Beginning of the six-word owned-cell headers. -/
  headers : ℕ
  /-- Beginning of the globally grouped six-word bottom bundle headers. -/
  bundleTable : ℕ
  /-- Number of parameter coordinates before the gadget counts. -/
  parameters : ℕ
  /-- Number of possible gadget IDs, fixed with the shortening identity. -/
  gadgets : ℕ
  /-- Per-gadget count bit width. -/
  countWidth : ℕ
  /-- Scalar width of the delivered private sidecar metadata. -/
  fieldWidth : ℕ
  /-- Reserved one-copy box body length before the separate sidecar. -/
  bodyCap : ℕ
  /-- Address of the literal zero word. -/
  zeroAddr : ℕ
  /-- Tail-width output words indexed by genuine global cell. -/
  tailWidths : ℕ
  /-- Reserved supplemental checker-row arena. -/
  supplement : ℕ
  /-- Address stride of that arena between global cells. -/
  supplementStride : ℕ
  /-- Address of the two supplemental counters per global cell. -/
  counters : ℕ

/-- Persistent physical output cursors across owned cells. -/
structure ReportCursor where
  /-- First unused packed metadata word. -/
  packed : ℕ
  /-- First unused five-word descriptor position. -/
  descriptors : ℕ
  /-- First unused indirect bit-address word. -/
  refs : ℕ
  /-- Number of complete operands already emitted. -/
  prior : ℕ

/-- One immutable site description, its public clone geometry, and the prescribed
use bits of the currently considered expanded assignment. -/
structure ReportBundle where
  /-- The six public physical operands read from the retained-site traversal. -/
  header : BundleHeader
  /-- The actual original factor description in the opaque box prefix. -/
  factors : List CellSparse.Factor
  /-- Listed weighted positions, with immutable one-copy relative staging lanes. -/
  positions : List Position
  /-- One true/false choice for each listed position and each copy, in that order. -/
  uses : Fin (positions.length*header.copies) → Bool

/-- An owned cell and the reports physically guessed before its private call. -/
structure ReportCell (l : ReportLayout) where
  /-- Global cell number in the prepared owned row. -/
  number : ℕ
  /-- Absolute RAM address of the cell's supplied words. -/
  external : ℕ
  /-- Number of original supplied words before the supplement. -/
  supplied : ℕ
  /-- Number of private wires before the supplied wires in the private assignment. -/
  privateWires : ℕ
  /-- First ordinal in the stable globally grouped bottom-bundle array. -/
  first : ℕ
  /-- The cell's actual retained bottom bundles in their native order. -/
  bundles : List ReportBundle
  /-- Checked gadget fields, little-endian per coordinate. -/
  counts : Fin l.gadgets → Fin l.countWidth → Bool

/-- The owned-cell ABI contains every cell, including an empty original-bundle range. -/
def ReportCell.headerWords {l : ReportLayout} (c : ReportCell l) : List ℕ :=
  [c.number,c.external,c.supplied,c.privateWires,c.first,c.first+c.bundles.length]

/-- Number of actual weighted-use bits in this bottom bundle. -/
def ReportBundle.useCount (b : ReportBundle) := b.positions.length*b.header.copies

/-- The exact compact choice stream, with each reported bit guessed once. -/
def ReportCell.bits {l : ReportLayout} (c : ReportCell l) : List Bool :=
  (List.ofFn fun g => List.ofFn (c.counts g)).flatten ++ c.bundles.flatMap (fun b => List.ofFn b.uses)

/-- Exact count-and-use width supplied to the typed task row builder. -/
def ReportCell.tailWidth {l : ReportLayout} (c : ReportCell l) : ℕ :=
  l.gadgets*l.countWidth+(c.bundles.map ReportBundle.useCount).sum

theorem ReportCell.bits_length {l : ReportLayout} (c : ReportCell l) : c.bits.length=c.tailWidth := by
  simp [bits,tailWidth,List.length_flatten,List.map_ofFn,
    Function.comp_def,List.ofFn_const]
  rfl

/-- The per-cell count writer starts immediately after the original supplied inputs. -/
def ReportCell.countFrame {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    DiagonalTallyOperandArray.Frame :=
  ⟨l.parameters,l.gadgets,l.countWidth,l.zeroAddr,q.packed,0,0,c.external+c.supplied,
    q.descriptors,q.refs,q.prior⟩

/-- A bundle's unary writer uses that site's decoded metadata and the current physical cursors. -/
def ReportBundle.frame (l : ReportLayout) (b : ReportBundle) (q : ReportCursor) (external : ℕ) :
    DiagonalTallyOperandArray.Frame :=
  ⟨l.parameters,l.gadgets,l.countWidth,l.zeroAddr,q.packed,b.positions.length,b.header.copies,
    external,q.descriptors,q.refs,q.prior⟩

/-- Reserve just the emitted words after the gadget block. -/
def ReportCursor.afterCounts (q : ReportCursor) (l : ReportLayout) : ReportCursor :=
  ⟨q.packed,q.descriptors+5*l.gadgets,q.refs+l.gadgets*l.countWidth,q.prior+l.gadgets⟩

/-- Reserve the count header, three fields per mark, and one operand per actual marked copy. -/
def ReportCursor.afterBundle (q : ReportCursor) (b : ReportBundle) : ReportCursor :=
  ⟨q.packed+1+3*b.positions.length,q.descriptors+5*b.useCount,q.refs+b.useCount,q.prior+b.useCount⟩

/-- The immutable source of the given flattened position/copy occurrence. -/
def ReportBundle.source (b : ReportBundle) (i : Fin b.useCount) : Position :=
  b.positions[i.val/b.header.copies]'(by
    have hi := i.isLt
    change i.val<b.positions.length*b.header.copies at hi
    have hp : 0<b.header.copies := by
      by_contra! hz
      have e : b.header.copies=0 := by omega
      simp [e] at hi
    exact (Nat.div_lt_iff_lt_mul hp).mpr hi)

/-- A real emitted use row, with the address of the source parameter and exponent, its
own report bit and the corresponding binary increment. -/
def ReportBundle.operand (b : ReportBundle) (q : ReportCursor) (external : ℕ) (i : Fin b.useCount) :
    Operand :=
  let a := q.packed+3*(i.val/b.header.copies)+1
  unaryOperand a (a+1) (q.refs+i.val) (external+i.val) (b.source i).parameter (b.source i).place (b.uses i)

/-- All chronological uses for the grouped bottom bundles, retaining exact physical addresses. -/
def bundleOperands : List ReportBundle → ReportCursor → ℕ → List Operand
  | [],_,_ => []
  | b::bs,q,a => List.ofFn (b.operand q a) ++ bundleOperands bs (q.afterBundle b) (a+b.useCount)

/-- The actual descriptor order of one owned cell, before the final cube suffix. -/
def ReportCell.operands {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) : List Operand :=
  (List.ofFn fun g => (c.countFrame q).countRow g (c.counts g)) ++
    bundleOperands c.bundles (q.afterCounts l) (c.external+c.supplied+l.gadgets*l.countWidth)

/-- The next owned cell inherits precisely the four advanced global cursors. -/
def ReportCell.after {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) : ReportCursor :=
  c.bundles.foldl ReportCursor.afterBundle (q.afterCounts l)

/-- The physical operand list of all owned cells in native order. -/
def cellOperands {l : ReportLayout} : List (ReportCell l) → ReportCursor → List Operand
  | [],_ => []
  | c::cs,q => c.operands q ++ cellOperands cs (c.after q)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportHeaderRun
section
/-! # Native reads of the six-word cell and bottom-bundle headers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA Packing.BottomReports

/-- The invariant frame-wide operands of the two nested scans. -/
def ReportLayout.stable (l : ReportLayout) (r : Reg → ℕ) : Prop :=
  r 2=l.control ∧ r 3=l.bundleTable ∧ r 9=l.parameters ∧ r 10=l.gadgets ∧
  r 11=l.countWidth ∧ r 12=l.zeroAddr ∧ r 17=l.fieldWidth ∧ r 23=l.fieldWidth+l.bodyCap

/-- The four output cursors at the beginning of a cell or bundle. -/
def ReportCursor.loaded (q : ReportCursor) (r : Reg → ℕ) : Prop :=
  r 20=q.packed ∧ r 30=q.descriptors ∧ r 31=q.refs ∧ r 32=q.prior

/-- The independently populated common directory and sparse-writer control scalars. -/
def ReportLayout.seed (l : ReportLayout) (q : ReportCursor) (owned : ℕ) (m : ℕ → ℕ) : Prop :=
  m (l.frame+92)=l.control ∧ m (l.frame+90)=owned ∧ m (l.frame+95)=l.parameters ∧
  m (l.frame+81)=l.zeroAddr ∧ m (l.frame+44)=q.descriptors ∧
  m (l.control+17)=l.headers ∧ m (l.control+19)=l.bundleTable ∧
  m (l.control+22)=l.countWidth ∧ m (l.control+23)=l.fieldWidth ∧ m (l.control+24)=l.bodyCap ∧
  m (l.control+25)=q.packed ∧ m (l.control+26)=q.refs ∧ m (l.control+27)=l.gadgets

/-- The compact header traversal starts with zero prior cell operands. -/
theorem prepareSetup_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : ReportLayout) (q : ReportCursor) (owned : ℕ) (fp : (pub 0).val=l.frame)
    (zero : q.prior=0) (seed : l.seed q owned (readings m))
    (frame : l.frame+95<2^w) (ctl : l.control+27<2^w) (data : l.headers+6*owned<2^w)
    (raw : l.fieldWidth+l.bodyCap<2^w) :
    ∃ es t, Runs pub mac prepareSetup s m es t m ∧ traceCost es ≤ prepareSetup.slots ∧
      l.stable (readings t) ∧ q.loaded (readings t) ∧
      (t 0).val=l.headers ∧ (t 1).val=l.headers+6*owned := by
  obtain ⟨ctrl,num,pars,zaddr,desc,heads,bundles,hc,field,body,packed,refs,u⟩ := seed
  simp only [readings] at ctrl num pars zaddr desc heads bundles hc field body packed refs u
  have safe : prepareSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [prepareSetup,readControl,readFrame,Code.block,Code.safeReadOnly,
      Code.evalNat,Function.update,addressOpFits,addressOp,readings,fp,ctrl,num,heads,field,body]
    omega
  obtain ⟨es,t,r,cost,eq⟩ := prepareSetup.runReadOnly pub mac m s safe
  refine ⟨es,t,r,cost,?_⟩
  change l.stable (readings t) ∧ q.loaded (readings t) ∧ readings t 0=_ ∧ readings t 1=_
  rw [eq]
  simp (config := {decide := true}) [prepareSetup,readControl,readFrame,Code.block,Code.evalNat,
    Function.update,addressOp,readings,fp,ctrl,num,pars,zaddr,desc,heads,bundles,hc,field,body,packed,
    refs,u,ReportLayout.stable,ReportCursor.loaded,zero,Nat.mul_comm 6]

/-- Local cursors immediately after reading the genuine owned header. -/
def ReportCell.entered {l : ReportLayout} (c : ReportCell l) (p : ℕ) (r : Reg → ℕ) : Prop :=
  r 0=p+6 ∧ r 7=c.number ∧ r 4=c.external+c.supplied ∧ r 15=c.privateWires ∧
  r 5=l.bundleTable+6*c.first ∧ r 6=l.bundleTable+6*(c.first+c.bundles.length) ∧
  r 22=c.external+c.supplied ∧ r 24=c.privateWires+c.supplied+l.gadgets*l.countWidth ∧
  r 8=l.supplement+c.number*l.supplementStride ∧ r 28=l.supplement+c.number*l.supplementStride ∧
  r 29=0 ∧ r 21=0

/-- All header arithmetic and native array cursors fit in this cell. -/
def ReportCell.headerFits {l : ReportLayout} (c : ReportCell l) (p w : ℕ) : Prop :=
  l.control+13<2^w ∧ p+6<2^w ∧ c.external+c.supplied<2^w ∧
  c.privateWires+c.supplied+l.gadgets*l.countWidth<2^w ∧
  l.bundleTable+6*(c.first+c.bundles.length)<2^w ∧ l.supplement+c.number*l.supplementStride<2^w

/-- Reading the actual compact row, without consulting the later typed task's extent,
provides the canonical private and external addresses for its own supplement. -/
theorem enterCell_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : ReportLayout) (c : ReportCell l) (p : ℕ)
    (hp : (s 0).val=p) (hs : l.stable (readings s)) (fit : c.headerFits p w)
    (supp : (m (l.control+12)).val=l.supplement) (stride : (m (l.control+13)).val=l.supplementStride)
    (row : CellPacket.WordsAt (readings m) p c.headerWords) :
    ∃ es t, Runs pub mac enterCell s m es t m ∧ traceCost es ≤ enterCell.slots ∧ c.entered p (readings t) := by
  obtain ⟨ctl,btable,_,u,Hc,_,_,_⟩ := hs
  simp only [readings] at ctl btable u Hc
  obtain ⟨hctl,hend,hext,hprivate,hpast,hsupp⟩ := fit
  have r0 := row ⟨0,by simp [ReportCell.headerWords]⟩
  have r1 := row ⟨1,by simp [ReportCell.headerWords]⟩
  have r2 := row ⟨2,by simp [ReportCell.headerWords]⟩
  have r3 := row ⟨3,by simp [ReportCell.headerWords]⟩
  have r4 := row ⟨4,by simp [ReportCell.headerWords]⟩
  have r5 := row ⟨5,by simp [ReportCell.headerWords]⟩
  simp [ReportCell.headerWords,readings] at r0 r1 r2 r3 r4 r5
  have hw : w≠0 := by rintro rfl; simp at hend
  have safe : enterCell.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [enterCell,consume,readControl,Code.block,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,readings,hp,ctl,btable,u,Hc,r0,r1,r2,r3,r4,r5,supp,stride,hw,
      Nat.add_assoc,Nat.mul_comm _ 6]
    omega
  obtain ⟨es,t,r,cost,eq⟩ := enterCell.runReadOnly pub mac m s safe
  refine ⟨es,t,r,cost,?_⟩
  rw [eq]
  simp (config := {decide := true}) [ReportCell.entered,enterCell,consume,readControl,Code.block,Code.evalNat,
    Function.update,addressOp,readings,hp,ctl,btable,u,Hc,r0,r1,r2,r3,r4,r5,supp,stride,Nat.add_assoc,
    Nat.mul_comm _ 6]

/-- The public six-word bundle row supplies exactly the addresses and dimensions used by the
private row writer. Its sidecar is at the fixed offset from the *delivered* site address. -/
theorem enterBundle_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (b : BundleHeader) (p skip : ℕ) (hp : (s 5).val=p) (hs : (s 23).val=skip)
    (hend : p+6<2^w) (hraw : b.siteSlot+skip<2^w) (row : CellPacket.WordsAt (readings m) p b.words) :
    ∃ es t, Runs pub mac enterBundle s m es t m ∧ traceCost es ≤ enterBundle.slots ∧
      (t 5).val=p+6 ∧ (t 16).val=b.siteSlot+skip ∧ (t 21).val=b.copies ∧
      (t 25).val=b.boxBase ∧ (t 26).val=b.stride ∧ (t 27).val=b.cap ∧ (t 19).val=b.orig := by
  have r0 := row ⟨0,by simp [BundleHeader.words]⟩
  have r1 := row ⟨1,by simp [BundleHeader.words]⟩
  have r2 := row ⟨2,by simp [BundleHeader.words]⟩
  have r3 := row ⟨3,by simp [BundleHeader.words]⟩
  have r4 := row ⟨4,by simp [BundleHeader.words]⟩
  have r5 := row ⟨5,by simp [BundleHeader.words]⟩
  simp [BundleHeader.words,readings] at r0 r1 r2 r3 r4 r5
  have hw : w≠0 := by rintro rfl; simp at hend
  have safe : enterBundle.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [enterBundle,consume,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      readings,hw,hp,hs,r0,Nat.add_assoc]; omega
  obtain ⟨es,t,r,cost,eq⟩ := enterBundle.runReadOnly pub mac m s safe
  refine ⟨es,t,r,cost,?_⟩
  change readings t 5=_ ∧ readings t 16=_ ∧ readings t 21=_ ∧ readings t 25=_ ∧
    readings t 26=_ ∧ readings t 27=_ ∧ readings t 19=_
  rw [eq]
  simp (config := {decide := true}) [enterBundle,consume,Code.block,Code.evalNat,Function.update,
    addressOp,readings,hp,hs,r0,r1,r2,r3,r4,r5,Nat.add_assoc]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteReportPermutation
section
/-! # Guessing bit-major field claims with the native count-bit loop

The native report loop guesses a flat word of fresh bits. The ordinary
gadget-major row decoder and the finite-field bit-major row decoder index
that same word in different rectangular shapes. Their bijection is exact
for every field cardinality and every subtotal width, including width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarRounds

open DiagonalTallyCellReports

/-- Rectangular index change that preserves the actual flat ordinal. -/
def reorder (m n : ℕ) : (Fin m × Fin n) ≃ (Fin n × Fin m) :=
  finProdFinEquiv.trans ((finCongr (Nat.mul_comm m n)).trans finProdFinEquiv.symm)

/-- Interpret a bit-major count table in the indices expected by the native report
guess loop. The map permutes coordinates, preserving every possible choice word. -/
def nativeCounts (m n : ℕ) : (Fin m → Fin n → Bool) ≃ (Fin m → Fin n → Bool) where
  toFun f := fun i j => let a := reorder m n (i,j); f a.2 a.1
  invFun f := fun i j => let a := (reorder m n).symm (j,i); f a.1 a.2
  left_inv f := by funext i j; simp
  right_inv f := by funext i j; simp

private theorem ordinal {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i,j)).val = i.val*n+j.val := by change _+_*_=_; ring

/-- Chronological row-major reading of the permuted counts gives exactly the
bit-major physical field payload accepted by the scalar tape table. -/
theorem nativeCounts_flatten (F : Type*) [Fintype F] {d : ℕ} (c : Index F → Fin d → Bool) :
    (List.ofFn fun v : Index F => List.ofFn ((nativeCounts (Fintype.card F) d c) v)).flatten = stream F c := by
  let q := Fintype.card F
  let read (k : Fin (q*d)) := let z : Fin d × Fin q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm q d) k); c z.2 z.1
  have first : (List.ofFn fun v : Fin q => List.ofFn ((nativeCounts q d c) v)).flatten = List.ofFn read := by
    rw [List.ofFn_mul]
    congr 2
    funext v
    apply congrArg List.ofFn
    funext j
    change read (finProdFinEquiv (v,j)) = read ⟨v.val*d+j.val,_⟩
    exact congrArg read (Fin.ext (ordinal v j))
  rw [first,List.ofFn_mul',stream]
  congr 2
  funext j
  apply congrArg List.ofFn
  funext v
  have fits : q*j.val+v.val < q*d := by
    simpa only [ordinal,Nat.mul_comm j.val q,Nat.mul_comm d q] using (finProdFinEquiv (j,v)).isLt
  have same : Fin.cast (Nat.mul_comm q d) (⟨q*j.val+v.val,fits⟩ : Fin (q*d)) = finProdFinEquiv (j,v) := by
    apply Fin.ext
    change q*j.val+v.val = _
    rw [ordinal,Nat.mul_comm q j.val]
  simp only [read,same,Equiv.symm_apply_apply]

/-- In the finite-field branch, all the native count guesses give the one canonical
bit-major exterior suffix. Empty weighted-use fields contribute no extra bits. -/
theorem report_bits {F : Type*} [Fintype F] (l : ReportLayout) (r : ReportCell l) (g : l.gadgets=Fintype.card F)
    (c : Index F → Fin l.countWidth → Bool)
    (counts : ∀ v j, r.counts v j=nativeCounts (Fintype.card F) l.countWidth c (Fin.cast g v) j)
    (use : ∀ b ∈ r.bundles, b.useCount=0) : r.bits = stream F c := by
  have empty : (r.bundles.flatMap (fun b => List.ofFn b.uses)) = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [List.length_flatMap]
    apply List.sum_eq_zero_iff.mpr
    intro k hk
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hk
    rw [List.length_ofFn]; exact use _ hb
  rw [ReportCell.bits,empty,List.append_nil,←nativeCounts_flatten F c]
  apply congrArg List.flatten
  simpa only [List.ofFn_congr g,Fin.cast_cast,Fin.cast_refl,id] using congrArg List.ofFn (show
    (fun v : Fin l.gadgets => List.ofFn (r.counts v)) =
      (fun v : Fin l.gadgets => List.ofFn ((nativeCounts (Fintype.card F) l.countWidth c) (Fin.cast g v))) from
    funext fun v => congrArg List.ofFn (funext (counts v)))

end FiniteScalarRounds

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalCellOperandOrder
section
/-! # The actual descriptor order of a processor's tally scanner

The writer emits each owned cell's reported counts before that cell's unary
positions, then emits its routed cube lookups. Moving the unary rows to the
front for the mathematical sum preserves the multiset of coordinate and value
pairs, even when many copies report the same parameter or a zero increment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.TapeWord DiagonalTallyMaterialize

/-- The actual source parameter, exponent and use bit of one marked copy. -/
def ReportBundle.usePair (b : ReportBundle) (i : Fin b.useCount) : ℕ × ℕ :=
  ((b.source i).parameter,if b.uses i then 2^(b.source i).place else 0)

/-- The true ordered sequence of binary increments for all marked copies in a cell. -/
def ReportCell.usePairs {l : ReportLayout} (c : ReportCell l) : List (ℕ × ℕ) :=
  c.bundles.flatMap fun b => List.ofFn b.usePair

/-- The checked little-endian gadget count fields of the same cell. -/
def ReportCell.countPairs {l : ReportLayout} (c : ReportCell l) : List (ℕ × ℕ) :=
  List.ofFn fun g : Fin l.gadgets => (l.parameters+g.val,value (List.ofFn (c.counts g)))

/-- Indirect RAM pointers, which advance separately at each bundle, give the designated
binary increment for each actual chronological report. -/
theorem bundleOperands_pairs (bs : List ReportBundle) (q : ReportCursor) (a : ℕ) :
    (bundleOperands bs q a).map Operand.pair = bs.flatMap (fun b => List.ofFn b.usePair) := by
  induction bs generalizing q a with
  | nil => rfl
  | cons b bs ih =>
    simp only [bundleOperands,List.map_append,List.map_ofFn,List.flatMap_cons,ih]
    exact congrArg (· ++ _) (congrArg List.ofFn (funext fun i =>
      unaryOperand_pair _ _ _ _ _ _ (b.uses i)))

/-- Every count operand uses its physical absolute source addresses and decodes the
same little-endian bits the private directory checked. -/
theorem ReportCell.operand_pairs {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.operands q).map Operand.pair = c.countPairs ++ c.usePairs := by
  rw [ReportCell.operands,List.map_append,List.map_ofFn,bundleOperands_pairs]
  exact congrArg (· ++ _) (congrArg List.ofFn (funext fun g => (c.countFrame q).count_pair g (c.counts g)))

/-- Reorder the emitted absolute-address descriptors of all owned cells, preserving
every repeated pair. The native writer itself still traverses the cells in order. -/
theorem cellOperands_pairs_perm {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    ((cellOperands cs q).map Operand.pair).Perm
      (cs.flatMap ReportCell.usePairs ++ cs.flatMap ReportCell.countPairs) := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih =>
    rw [cellOperands,List.map_append,ReportCell.operand_pairs]
    simp only [List.flatMap_cons,List.append_assoc]
    let swap : (c.countPairs ++ (c.usePairs ++ cs.flatMap ReportCell.usePairs)).Perm
        ((c.usePairs ++ cs.flatMap ReportCell.usePairs) ++ c.countPairs) := List.perm_append_comm
    have moved := swap.append_right (cs.flatMap ReportCell.countPairs)
    apply (List.Perm.append_left _ (List.Perm.append_left _ (ih (c.after q)))).trans
    simpa only [List.append_assoc] using moved

variable {l : ReportLayout} {Site : Type*} [Fintype Site]
    (c : ReportCell l) (cell : Cube.Physical.NativeLedger.CellRead Site l.gadgets)
    (fields : cell.directory.reportedCounts = countFields (c.privateWires+c.supplied) l.gadgets l.countWidth)
    (source : ∀ g j, c.counts g j = cell.bank (c.privateWires+c.supplied+g.val*l.countWidth+j.val))

include source fields in
/-- The physical scanner's absolute-address count row agrees with the relative private
directory's reported field, and therefore with the sum of this cell's original site IDs. -/
theorem countPair_siteSum (g : Fin l.gadgets) (q : ReportCursor) :
    ((c.countFrame q).countRow g (c.counts g)).pair =
      (l.parameters+g.val,∑ v : Site, ((cell.observed v).filterMap Prod.snd).count g.val) := by
  have valid : CellSparse.countsValid cell.bank cell.directory.reportedCounts
      ((List.ofFn cell.order).flatMap cell.observed) := by
    by_contra hn
    apply cell.pass
    simp [CellSparse.Directory.weight,cell.reads,hn]
  rw [show c.counts g = fun j => cell.bank (c.privateWires+c.supplied+g.val*l.countWidth+j.val)
    from funext (source g)]
  refine ((c.countFrame q).count_pair_checked g _ cell.bank cell.directory fields _ valid).trans ?_
  rw [CellSparse.count_site_ids,List.map_ofFn,List.sum_ofFn]
  exact congrArg (Prod.mk _) (cell.order.sum_comp (fun v => ((cell.observed v).filterMap Prod.snd).count g.val))

/-- Source ordinal of a physical unary report, distinguishing cells, bundle occurrences,
and every original position/copy pair even when the stored values agree. -/
abbrev UseOccurrence {l : ReportLayout} (cs : List (ReportCell l)) :=
  (i : Fin cs.length) × (j : Fin cs[i].bundles.length) × Fin cs[i].bundles[j].useCount

/-- The parameter and binary increment read at this genuine report position. -/
def occurrencePair {l : ReportLayout} (cs : List (ReportCell l)) (u : UseOccurrence cs) : ℕ × ℕ :=
  cs[u.1].bundles[u.2.1].usePair u.2.2

private theorem count_flatMap {α β : Type*} [BEq β] (xs : List α) (f : α → List β) (p : β) :
    (xs.flatMap f).count p = ∑ i : Fin xs.length, (f xs[i]).count p := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (List.flatMap f (x::xs)).count p = ∑ i : Fin (xs.length+1), (f (x::xs)[i]).count p
    rw [List.flatMap_cons,List.count_append,Fin.sum_univ_succ,ih]
    rfl

private theorem count_ofFn {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α] {n : ℕ} (f : Fin n → α) (x : α) :
    (List.ofFn f).count x = ∑ i, if f i = x then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ,List.count_cons,ih]
    simp only [beq_iff_eq]
    by_cases h : f 0 = x
    · rw [h]; simp only [ite_true]; omega
    · simp only [h,ite_false,Nat.add_zero,Nat.zero_add]

/-- Exact resource charge of the physical sparse report stream. -/
theorem occurrence_card {l : ReportLayout} (cs : List (ReportCell l)) :
    Fintype.card (UseOccurrence cs) = ∑ i : Fin cs.length, ∑ j : Fin cs[i].bundles.length,
      cs[i].bundles[j].useCount := by
  simp only [UseOccurrence,Fintype.card_sigma,Fintype.card_fin]

/-- Moving actual report rows to any enumeration of their original power slots preserves
the exact coordinate/value pairs, including repeated and rejected-bit contributions. -/
theorem usePairs_perm {l : ReportLayout} {Slots : Type*} [Fintype Slots] {n : ℕ}
    (cs : List (ReportCell l)) (source : UseOccurrence cs ≃ Slots)
    (order : Fin n ≃ Slots) (read : Slots → ℕ × ℕ)
    (aligned : ∀ u, occurrencePair cs u = read (source u)) :
    (cs.flatMap ReportCell.usePairs).Perm (List.ofFn fun j => read (order j)) := by
  apply List.perm_iff_count.mpr
  intro p
  let term (u : Slots) : ℕ := if read u = p then 1 else 0
  have natural : (cs.flatMap ReportCell.usePairs).count p =
      ∑ u : UseOccurrence cs, if occurrencePair cs u = p then 1 else 0 := by
    simp only [count_flatMap,ReportCell.usePairs,count_ofFn,UseOccurrence,Fintype.sum_sigma,occurrencePair]
    congr 1
  rw [natural,count_ofFn]
  simp_rw [aligned]
  exact (source.sum_comp term).trans (order.sum_comp term).symm

/-- The same incidence identification gives a uniform upper bound on the number of
actual unary descriptor writes, without scanning every parameter at every cell. -/
theorem useCount_le {l : ReportLayout} {Slots : Type*} [Fintype Slots]
    (cs : List (ReportCell l)) (source : UseOccurrence cs ↪ Slots) :
    (∑ i : Fin cs.length, ∑ j : Fin cs[i].bundles.length, cs[i].bundles[j].useCount) ≤ Fintype.card Slots :=
  (occurrence_card cs).symm.le.trans (Fintype.card_le_of_injective _ source.injective)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalReportLedger
section
/-! # The complete emitted report and cube descriptor list has the physical path tally

A private cell checks its own reported digit addresses while the scanner uses
absolute RAM addresses. The two operands are compared only by their coordinate
and natural value. The proof also permits repeated, equal cube IDs and zero
unary increments at different true report positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open Crossing Diagonal Diagonal.CellEntries DiagonalTallyMaterialize DiagonalTallyCellReports
open scoped BigOperators Classical

variable {l : ReportLayout} {n d blocks b h K s D B T : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {N : Network D P bits} {cell : N.Site → Cell}
variable (tags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets)))
    (pos : Packet n d blocks → TableEntry n b h K s → Fin l.gadgets)
    (words : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
    (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t)
    (uses : PowerSlot (Fin T) (Fin l.parameters) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} l.gadgets)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)
    (reports : Cell → ReportCell l)

/-- The actual compact team-cell enumeration used by its native report writer. -/
noncomputable abbrev teamReports := List.ofFn fun j => reports (o.cells j).val

omit [DecidableEq Cell] [Fintype Cell] in
/-- Every checked physical count row has the same arithmetic content as the
relative digit words of the merged private checker. -/
theorem reportCountPairs (c : Cell)
    (fields : (cells c).directory.reportedCounts =
      countFields ((reports c).privateWires+(reports c).supplied) l.gadgets l.countWidth)
    (data : ∀ g j, (reports c).counts g j =
      (cells c).bank ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val))
    (q : ReportCursor) :
    (reports c).countPairs = List.ofFn fun g => ((cells c).operand l.parameters g).pair := by
  apply congrArg List.ofFn
  funext g
  let f := (reports c).countFrame q
  exact (f.count_pair g ((reports c).counts g)).symm.trans
    ((countPair_siteSum (reports c) (cells c) fields data g q).trans ((cells c).operand_pair l.parameters g).symm)

omit [Fintype Cell] [DecidableEq Cell] in
/-- The true native chronological descriptor list can be used directly in
the allocated natural tally theorem. Its reported count fields are forced by the
passing private directory, its unary slots are identified once each in the physical
sidecars and its last words are the actual routed packet lookups. -/
theorem emittedPairs_perm (q : ReportCursor) (cube : Fin o.nVertex → Operand)
    (source : UseOccurrence (teamReports tags words label team a t o reports) ≃
      {i // routedPowerOwner tags words label team a i = t})
    (align : ∀ u, let i := (source u).val
      occurrencePair (teamReports tags words label team a t o reports) u =
        (i.2.1.val,if (uses i).bit then 2^i.2.2.val else 0))
    (fields : ∀ c, (cells c).directory.reportedCounts =
      countFields ((reports c).privateWires+(reports c).supplied) l.gadgets l.countWidth)
    (data : ∀ c g j, (reports c).counts g j =
      (cells c).bank ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val))
    (lookup : ∀ j, (cube j).pair = (l.parameters+(pathPacketID pos a (o.vertices j).val).val,1)) :
    ((cellOperands (teamReports tags words label team a t o reports) q ++ List.ofFn cube).map Operand.pair).Perm
      ((operands tags pos words label team a t o uses cells packets).map Operand.pair) := by
  let cs := teamReports tags words label team a t o reports
  let val := fun i : {i // routedPowerOwner tags words label team a i = t} =>
    (i.val.2.1.val,if (uses i.val).bit then 2^i.val.2.2.val else 0)
  have hu := usePairs_perm cs source o.uses val align
  have hc : cs.flatMap ReportCell.countPairs =
      (List.ofFn fun j => List.ofFn fun g => ((cells (o.cells j).val).operand l.parameters g).pair).flatten := by
    rw [List.flatMap_def,List.map_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    exact reportCountPairs cells reports _ (fields _) (data _) q
  have hp : (List.ofFn cube).map Operand.pair =
      List.ofFn fun j => (l.parameters+(pathPacketID pos a (o.vertices j).val).val,1) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext lookup)
  rw [List.map_append,hp,operands]
  simp only [List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def,unaryOperand_pair,packetOperand_pair]
  apply List.Perm.append_right
  apply (cellOperands_pairs_perm cs q).trans
  rw [hc]
  exact hu.append_right _

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalChronologicalUseRead
section
/-! # Addressing a numbered power slot at its actual native report occurrence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open DiagonalTallyCellReports DiagonalTallyMaterialize
open scoped Classical

variable {l : ReportLayout}

/-- The physical cursor before this cell and bundle, including all preceding
count fields and listed copies. All four addresses are the ones used by the
native unary operand writer. -/
def occurrenceRead (reports : List (ReportCell l)) (start : ReportCursor) (u : UseOccurrence reports) : UseRead :=
  let cell := reports[u.1]
  let bundle := cell.bundles[u.2.1]
  let q := (reports.take u.1.val).foldl (fun q c => c.after q) start
  let earlier := cell.bundles.take u.2.1.val
  let atBundle := earlier.foldl ReportCursor.afterBundle (q.afterCounts l)
  let atBit := cell.external+cell.supplied+l.gadgets*l.countWidth+(earlier.map ReportBundle.useCount).sum
  let param := atBundle.packed+3*(u.2.2.val/bundle.header.copies)+1
  ⟨param,param+1,atBundle.refs+u.2.2.val,atBit+u.2.2.val,bundle.uses u.2.2⟩

/-- A zero increment at a real report position is equivalent to a false use
bit, since every binary place has positive weight. -/
theorem occurrenceRead_bit {reports : List (ReportCell l)} (start : ReportCursor) (u : UseOccurrence reports)
    (param place : ℕ) (active : Bool)
    (pair : occurrencePair reports u = (param,if active then 2^place else 0)) :
    (occurrenceRead reports start u).bit = active := by
  have value := congrArg Prod.snd pair
  let b := reports[u.1].bundles[u.2.1]
  change (if b.uses u.2.2 then 2^(b.source u.2.2).place else 0) =
    (if active then 2^place else 0) at value
  change b.uses u.2.2=active
  cases h : b.uses u.2.2 <;> cases active <;> simp_all
  exact (Nat.ne_of_lt (Nat.two_pow_pos place)) value

variable {Team Slot : Type*} (owner : Slot → Team) (reports : Team → List (ReportCell l))
    (cursor : Team → ReportCursor) (source : ∀ t,UseOccurrence (reports t) ≃ {i : Slot // owner i=t})

/-- Decode each slot in the report list of the processor that currently owns
its physical site. This retains the actual bit pointer even when that bit is zero. -/
noncomputable def ownedOccurrenceRead (i : Slot) : UseRead :=
  occurrenceRead (reports (owner i)) (cursor (owner i)) ((source (owner i)).symm ⟨i,rfl⟩)

/-- Agreement at each emitted position supplies the native use bit for every
mathematical slot, through the inverse of its actual owning report directory. -/
theorem ownedOccurrenceRead_bit (param place : Slot → ℕ) (active : Slot → Bool)
    (aligned : ∀ t u, let i := (source t u).val
      occurrencePair (reports t) u = (param i,if active i then 2^(place i) else 0))
    (i : Slot) : (ownedOccurrenceRead owner reports cursor source i).bit = active i := by
  let u := (source (owner i)).symm ⟨i,rfl⟩
  have pair := aligned (owner i) u
  dsimp only at pair
  rw [show (source (owner i) u).val=i by exact congrArg Subtype.val ((source (owner i)).apply_symm_apply _)] at pair
  exact occurrenceRead_bit _ u _ _ _ pair

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportMemory
section
/-! # Chronological memory images of the compact cell report traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyBits TallySidecar Packing.BottomReports
open private decoded_field from OAI.Fused.B0327x1

/-- The decoded sidecar's chronological word writes have exactly the literal natural values. -/
theorem packed_readings {w : ℕ} (m : Memory w) (a H : ℕ) (ps : List Position) (hw : H ≤ w)
    (valid : Fits H ps) :
    readings (outputMemory m a (words H ps))=Writer.write (readings m) a (fields ps) := by
  funext k
  have len : (words H ps).length=(fields ps).length := by simp [words]
  by_cases here : a ≤ k ∧ k<a+(fields ps).length
  · let i : Fin (fields ps).length := ⟨k-a,by omega⟩
    have eq : k=a+i.val := by dsimp [i]; omega
    rw [eq,Writer.write_read]
    exact decoded_field m a H ps hw valid _ i.isLt
  · have ho : k<a ∨ a+(fields ps).length ≤ k := by omega
    rw [Writer.write_outside _ _ _ _ ho]
    exact congrArg Fin.val (outputMemory_outside _ _ _ _ (len ▸ ho))

/-- Physical guesses write the specified bit values, once at each consecutive address. -/
theorem guessed_readings {w : ℕ} (m : Memory w) (a : ℕ) (bs : List Bool) (hw : 1<2^w) :
    readings (putBits m a bs)=Writer.write (readings m) a (bs.map Bool.toNat) := by
  funext k
  by_cases here : a ≤ k ∧ k<a+bs.length
  · let i : Fin bs.length := ⟨k-a,by omega⟩
    let j : Fin (bs.map Bool.toNat).length := ⟨i.val,by simp⟩
    have eq : k=a+i.val := by dsimp [i]; omega
    rw [eq,show a+i.val=a+j.val by rfl,Writer.write_read]
    change (putBits m a bs (a+i.val)).val=(bs.map Bool.toNat)[i.val]
    rw [putBits_get,wordBit_val hw,List.getElem_map]
  · have ho : k<a ∨ a+bs.length ≤ k := by omega
    rw [Writer.write_outside _ _ _ _ (by simpa using ho)]
    exact congrArg Fin.val (putBits_outside _ _ _ _ ho)

/-- Cursors for one cell's compact tail, its binding packet and the persistent operand arrays. -/
structure LocalReportCursor extends ReportCursor where
  /-- Absolute next use-bit address in the team's supplied array. -/
  external : ℕ
  /-- Corresponding use address in the complete private assignment. -/
  privateUse : ℕ
  /-- Current output position within this cell's supplemental packet. -/
  supplement : ℕ
  /-- Number of supplemental checker records already emitted. -/
  previousRows : ℕ

/-- Exact local state advance from one genuine original bundle. -/
def LocalReportCursor.advance (a : LocalReportCursor) (b : ReportBundle) : LocalReportCursor :=
  ⟨a.toReportCursor.afterBundle b,a.external+b.useCount,a.privateUse+b.useCount,
    a.supplement+9*b.positions.length+6,a.previousRows+b.positions.length+1⟩

/-- One private box's staged lane in the immutable scalar field order. -/
def ReportBundle.relative (b : ReportBundle) (i : ℕ) := ((b.positions[i]?).map Position.stagedReportRel).getD 0

/-- Public strided checker rows emitted for this original bundle. -/
def ReportBundle.rows (b : ReportBundle) (q : LocalReportCursor) : List CellSparse.Record :=
  let f := b.header.writer q.packed q.privateUse q.supplement q.previousRows
  f.rows b.relative b.positions.length ++ [f.zeroRow b.positions.length]

/-- Exact numerical memory image of the native bundle's three distinct outputs. -/
def ReportBundle.image (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) (m : ℕ → ℕ) : ℕ → ℕ :=
  let packed := Writer.write m q.packed (fields b.positions)
  let checked := Writer.write packed q.supplement ((b.rows q).flatMap CellSparse.Packet.record)
  (b.frame l q.toReportCursor q.external).image .unary checked

/-- The local register contents at the start of a genuine bundle iteration. -/
def LocalReportCursor.ready (q : LocalReportCursor) (l : ReportLayout) (p stop : ℕ) (r : Reg → ℕ) : Prop :=
  l.stable r ∧ q.toReportCursor.loaded r ∧ r 5=p ∧ r 6=stop ∧ r 22=q.external ∧
    r 24=q.privateUse ∧ r 28=q.supplement ∧ r 29=q.previousRows

/-- The scalar address and capacity bounds for the true sidecar and its compact outputs. -/
structure ReportBundle.Input {w : ℕ} (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor)
    (p description : ℕ) (m : ℕ → ℕ) : Prop where
  /-- The six-word row produced by the genuine public placement and stable grouping. -/
  header : CellPacket.WordsAt m p b.header.words
  /-- The complete private string, including its actual opaque box and marked site rows. -/
  received : ∀ j : Fin description, m (b.header.siteSlot+j.val)=
    (CellSparse.Packet.Source.siteWithTally l.fieldWidth l.bodyCap b.factors (bits l.fieldWidth b.positions) j).toNat
  /-- The opaque prefix fits in its common reservation. -/
  bodyRoom : (CellSparse.Packet.Source.boxBody b.factors).length ≤ l.bodyCap
  /-- Actual marked metadata fits in the delivered site slice. -/
  descriptionRoom : l.fieldWidth+l.bodyCap+(bits l.fieldWidth b.positions).length ≤ description
  /-- The site metadata width fits a machine word. -/
  width : l.fieldWidth ≤ w
  /-- All immutable numeric metadata fields fit in their declared bit width. -/
  values : TallySidecar.Fits l.fieldWidth b.positions
  /-- The physical public header fits. -/
  headerEnd : p+6<2^w
  /-- The supplied literal description interval fits. -/
  rawEnd : b.header.siteSlot+description<2^w
  /-- The packed metadata and raw literal intervals are disjoint. -/
  rawPacked : b.header.siteSlot+description ≤ q.packed ∨
    q.packed+1+3*b.positions.length ≤ b.header.siteSlot
  /-- Strided row writer bounds from the actual geometry and immutable marked positions. -/
  rowFit : (b.header.writer q.packed q.privateUse q.supplement q.previousRows).Fits w
    b.positions.length b.relative
  /-- Every indirect address and operand-count update fits. -/
  operandFit : (b.frame l q.toReportCursor q.external).Fits .unary w
  /-- The first packed scalar survives both later output arrays. -/
  outputAfter : q.packed<q.refs ∧ q.packed<q.descriptors

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportBundleStep
section
/-! # Consuming a real retained-site header and its delivered private payload -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyBits TallySidecar Packing.BottomReports

/-- Registers with fixed input data throughout the cell traversal. -/
def stableRegs : List Reg := [2,3,9,10,11,12,17,23]

/-- The layout-wide input registers remain available across native fragments that do not write them. -/
theorem ReportLayout.stable_after {w : ℕ} (l : ReportLayout) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {c : Code} {s m es t mt} (r : Runs pub mac c s m es t mt)
    (hs : l.stable (readings s)) (kept : stableRegs.all c.keeps=true) : l.stable (readings t) := by
  have eq (j : Reg) (hj : j∈stableRegs) : readings t j=readings s j :=
    congrArg Fin.val (r.keepsReg ((List.all_eq_true.mp kept) j hj))
  simpa only [ReportLayout.stable,eq 2 (by decide),eq 3 (by decide),eq 9 (by decide),eq 10 (by decide),
    eq 11 (by decide),eq 12 (by decide),eq 17 (by decide),eq 23 (by decide)] using hs

/-- Explicit tick allowance charged to one source description and its actual weighted copies. -/
def ReportBundle.cost (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) :=
  enterBundle.slots + (TallySidecar.headerSetup.slots+DiagonalTallyBits.ticks 1 l.fieldWidth+rowsSetup.slots+
  DiagonalTallyBits.ticks (3*b.positions.length) l.fieldWidth + (28*b.positions.length+23)+
  (b.frame l q.toReportCursor q.external).cost .unary+advancePacked.slots)

/-- One whole bundle iteration consumes the genuine six-word geometry row and opaque site
string. The next cursor state and numerical memory image contain no predicted reads. -/
theorem ReportBundle.runs {w : ℕ} (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor)
    (p stop description : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ready : q.ready l p stop (readings s)) (input : b.Input (w := w) l q p description (readings m)) :
    ∃ es t mt, Runs pub mac bundleReports s m es t mt ∧ traceCost es ≤ b.cost l q ∧
      (q.advance b).ready l (p+6) stop (readings t) ∧ readings mt=b.image l q (readings m) := by
  obtain ⟨stable,loaded,ptr,stopReg,ext,priv,supp,rows⟩ := ready
  obtain ⟨ctrl,tab,params,gadgets,width,zero,H,skip⟩ := stable
  obtain ⟨packed,descs,refs,prior⟩ := loaded
  have data := input.descriptionRoom
  have rawEnd := input.rawEnd
  obtain ⟨a,t₁,r₁,c₁,next,site,copies,base,stride,cap,orig⟩ :=
    enterBundle_runs pub mac s m b.header p _ ptr skip input.headerEnd (by omega) input.header
  let f := b.frame l q.toReportCursor q.external
  let g := b.header.writer q.packed q.privateUse q.supplement q.previousRows
  have keep (j : Reg) (hj : enterBundle.keeps j=true) : readings t₁ j=readings s j :=
    congrArg Fin.val (r₁.keepsReg hj)
  have lf : f.Loaded (readings t₁) := ⟨(keep 9 (by decide)).trans params,(keep 10 (by decide)).trans gadgets,
    (keep 11 (by decide)).trans width,(keep 12 (by decide)).trans zero,(keep 20 (by decide)).trans packed,
    copies,(keep 22 (by decide)).trans ext,(keep 30 (by decide)).trans descs,(keep 31 (by decide)).trans refs,
    (keep 32 (by decide)).trans prior⟩
  have lg : g.loaded (.ofWords t₁ m) := ⟨⟨orig,(keep 20 (by decide)).trans packed,copies,base,stride,cap⟩,
    (keep 24 (by decide)).trans priv,(keep 28 (by decide)).trans supp,(keep 29 (by decide)).trans rows⟩
  have raw := delivered_words m b.header.siteSlot l.fieldWidth l.bodyCap b.factors b.positions
    input.bodyRoom input.descriptionRoom input.received
  have len := bits_length l.fieldWidth b.positions
  have rawRoom : b.header.siteSlot+l.fieldWidth+l.bodyCap+(1+3*b.positions.length)*l.fieldWidth<2^w := by
    rw [← Nat.mul_comm,← len]; omega
  have sideRoom := input.operandFit.sideEnd
  change q.packed+1+3*b.positions.length<2^w at sideRoom
  have apart := input.rawPacked
  have rawSep : b.header.siteSlot+l.fieldWidth+l.bodyCap+(1+3*b.positions.length)*l.fieldWidth ≤ q.packed ∨
      q.packed+(1+3*b.positions.length) ≤ b.header.siteSlot+l.fieldWidth+l.bodyCap := by
    rw [← Nat.mul_comm,← len]; omega
  obtain ⟨e,t,mt,r₂,c₂,img,post⟩ := bundleKernel_runs pub mac t₁ m f g _ _ b.positions b.relative lf lg
    input.operandFit input.rowFit rfl (by simpa [Nat.add_assoc] using site) ((keep 17 (by decide)).trans H)
    input.width rawRoom (by change q.packed+(1+3*b.positions.length)<2^w; omega)
    rawSep
    input.values raw (fun i hi => by simp [ReportBundle.relative,List.getElem?_eq_getElem hi])
    input.outputAfter.1 input.outputAfter.2
  have run := r₁.seq r₂
  refine ⟨_,t,mt,run,?_,?_,?_⟩
  · rw [show traceCost (a++e)=traceCost a+traceCost e from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add c₁ c₂
  · refine ⟨l.stable_after run ⟨ctrl,tab,params,gadgets,width,zero,H,skip⟩ (by decide),
      ⟨post.packed,post.descriptors,post.refs,post.operands⟩,?_,?_,post.external,
      post.privateUse,post.supplement,post.supplementCount⟩
    · exact (congrArg Fin.val (r₂.keepsReg (by decide))).trans next
    · exact (congrArg Fin.val (run.keepsReg (by decide))).trans stopReg
  · rw [img]
    unfold bundleImage ReportBundle.image
    rw [packed_readings _ _ _ _ input.width input.values]
    rfl

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportPublish
section
/-! # Publishing supplemental counters and guessing the actual compact report bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM Packing.BottomReports

/-- Actual terminal register values after the cell's count and bundle writers. -/
structure ReportCell.PublishRegs {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor)
    (r : Reg → ℕ) : Prop where
  control : r 2 = l.control
  number : r 7 = c.number
  start : r 4 = c.external+c.supplied
  packet : r 8 = l.supplement+c.number*l.supplementStride
  external : r 22 = q.external
  supplement : r 28 = q.supplement
  rows : r 29 = q.previousRows

/-- Bounds and pointer reads for the terminal three native stores. The tail-directory
pointer is read after both counter stores. -/
structure ReportCell.PublishFit {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor)
    (w : ℕ) (m : ℕ → ℕ) : Prop where
  counters : m (l.control+14) = l.counters
  widths : m (l.control+7) = l.tailWidths
  controlEnd : l.control+14 < 2^w
  counterEnd : l.counters+2*c.number+1 < 2^w
  widthEnd : l.tailWidths+c.number < 2^w
  supplementLe : l.supplement+c.number*l.supplementStride ≤ q.supplement
  externalLe : c.external+c.supplied ≤ q.external
  firstClear : l.control+7 ≠ l.counters+2*c.number
  pastClear : l.control+7 ≠ l.counters+2*c.number+1

/-- Memory after installing the record count, its actual scalar payload length, and the
exact number of supplemental bits obtained from the external cursor difference. -/
def ReportCell.publishImage {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor)
    (m : ℕ → ℕ) : ℕ → ℕ :=
  let counted := Writer.write m (l.counters+2*c.number)
    [q.previousRows,q.supplement-(l.supplement+c.number*l.supplementStride)]
  Function.update counted (l.tailWidths+c.number) (q.external-(c.external+c.supplied))

/-- The actual bit guesses follow the three scalar stores in chronological order. -/
def ReportCell.finalImage {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor) (m : ℕ → ℕ) :=
  Writer.write (c.publishImage q m) (c.external+c.supplied) (c.bits.map Bool.toNat)

/-- Every physical report lane contains its prescribed choice in the complete image. -/
theorem ReportCell.finalBits {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor) (m : ℕ → ℕ) :
    CellPacket.WordsAt (c.finalImage q m) (c.external+c.supplied) (c.bits.map Bool.toNat) :=
  Writer.write_read _ _ _

/-- The two counter words and the actual tail width survive the subsequent guesses
when their physical addresses lie outside the compact bit interval. -/
theorem ReportCell.finalCounters {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor) (m : ℕ → ℕ)
    (eqEnd : q.external=c.external+c.supplied+c.tailWidth)
    (separate : l.tailWidths+c.number < l.counters+2*c.number ∨ l.counters+2*c.number+2 ≤ l.tailWidths+c.number)
    (counterGap : l.counters+2*c.number+2 ≤ c.external+c.supplied ∨ q.external ≤ l.counters+2*c.number)
    (widthGap : l.tailWidths+c.number < c.external+c.supplied ∨ q.external ≤ l.tailWidths+c.number) :
    CellPacket.WordsAt (c.finalImage q m) (l.counters+2*c.number)
      [q.previousRows,q.supplement-(l.supplement+c.number*l.supplementStride)] ∧
    c.finalImage q m (l.tailWidths+c.number)=c.tailWidth := by
  have len : (c.bits.map Bool.toNat).length=c.tailWidth := by simp [bits_length]
  constructor
  · intro i
    have hi : i.val<2 := i.isLt
    rw [finalImage,Writer.write_outside _ _ _ _ (by rw [len]; omega),publishImage,
      Function.update_of_ne (by omega)]
    exact Writer.write_read _ _ _ i
  · rw [finalImage,Writer.write_outside _ _ _ _ (by rw [len]; omega),publishImage,Function.update_self,eqEnd]
    omega

private theorem publish_trace {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {es t mt} (r : Runs pub mac publishCell s m es t mt) :
    TraceOK es [] publishCell.slots := by
  have h := effect_runs pub mac false s m publishCell (by decide)
  obtain ⟨rfl,_,_⟩ := r.unique_of_deterministic (by decide) h
  simp [publishCell,readControl,Code.block,effect,TraceOK,tick,Code.slots]

/-- Native execution writes both counters and the tail width, resets the bit cursor,
and leaves the exact positive deterministic trace. -/
theorem publishCell_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : LocalReportCursor)
    (regs : c.PublishRegs q (readings s)) (fit : c.PublishFit q w (readings m)) :
    ∃ es t mt, Runs pub mac publishCell s m es t mt ∧ TraceOK es [] publishCell.slots ∧
      traceCost es=publishCell.slots ∧ readings mt=c.publishImage q (readings m) ∧
      readings t 22=c.external+c.supplied ∧ readings t 18=q.external-(c.external+c.supplied) := by
  let z := NatState.ofWords s m
  obtain ⟨r₂,r₇,r₄,r₈,r₂₂,r₂₈,r₂₉⟩ := regs
  obtain ⟨hc,ht,bc,br,bt,hs,he,clear₁,clear₂⟩ := fit
  change z.reg 2=_ at r₂
  change z.reg 7=_ at r₇
  change z.reg 4=_ at r₄
  change z.reg 8=_ at r₈
  change z.reg 22=_ at r₂₂
  change z.reg 28=_ at r₂₈
  change z.reg 29=_ at r₂₉
  change z.mem (l.control+14)=_ at hc
  change z.mem (l.control+7)=_ at ht
  have hw : w ≠ 0 := by rintro rfl; simp at bc
  have safe : publishCell.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [publishCell,readControl,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Function.update,hw,r₂,r₇,r₄,r₈,r₂₂,r₂₈,
      r₂₉,hc,ht,clear₁,clear₂,bc,br,bt,hs,he]
    omega
  obtain ⟨es,t,mt,r,_,state⟩ := publishCell.runFixed pub mac s m safe
  change NatState.ofWords t mt = publishCell.fixedEval (readings pub) z at state
  have tr := publish_trace pub mac s m r
  refine ⟨es,t,mt,r,tr,(plain_return publishCell (by decide) r).1.trans tr.1,?_,?_,?_⟩
  · change (NatState.ofWords t mt).mem = _
    rw [state]
    simp (config := {decide := true}) [publishCell,readControl,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      ReportCell.publishImage,Writer.write,Function.update,r₂,r₇,r₄,r₈,r₂₂,r₂₈,r₂₉,hc,ht,clear₁,clear₂]
    rfl
  · change (NatState.ofWords t mt).reg 22 = _
    rw [state]
    simp [publishCell,readControl,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,r₄]
  · change (NatState.ofWords t mt).reg 18 = _
    rw [state]
    simp [publishCell,readControl,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,r₄,r₂₂]

/-- All and only the actual report choices are consumed on this execution. Its counter
stores, compact report image and native tick charge refer to the same path. -/
theorem publishGuess_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : LocalReportCursor)
    (regs : c.PublishRegs q (readings s)) (fit : c.PublishFit q w (readings m))
    (eqEnd : q.external=c.external+c.supplied+c.tailWidth) :
    ∃ es t mt, Runs pub mac (.seq publishCell guessReports) s m es t mt ∧
      TraceOK es c.bits (publishCell.slots+(6*c.bits.length+6)) ∧
      traceCost es=publishCell.slots+(6*c.bits.length+6) ∧ readings mt=c.finalImage q (readings m) ∧
      ∀ j : Reg, j.val<33 → j≠18 → j≠22 → t j=s j := by
  obtain ⟨xs,u,mu,ru,tu,_,mi,hs,hn⟩ := publishCell_runs pub mac s m l c q regs fit
  have he := (s 22).isLt
  change readings s 22 < 2^w at he
  rw [regs.external,eqEnd] at he
  have hl : (u 18).val=c.bits.length := by rw [show (u 18).val=_ from hn,eqEnd,c.bits_length]; omega
  obtain ⟨ys,t,rt,tt,keep⟩ := guessReports_runs pub mac u mu (c.external+c.supplied) c.bits hs hl
    (by rwa [c.bits_length])
  have run := ru.seq rt
  have tr : TraceOK (xs++ys) c.bits (publishCell.slots+(6*c.bits.length+6)) := by
    simpa only [List.nil_append] using tu.append tt
  refine ⟨_,_,_,run,tr,(plain_return _ (by decide) run).1.trans tr.1,?_,?_⟩
  · rw [guessed_readings _ _ _ (by have := fit.controlEnd; omega),mi]
    rfl
  · intro j hj h18 h22
    have kept : ∀ i : Reg, i.val<33 → i≠18 → i≠22 → publishCell.keeps i=true := by decide
    exact (keep j hj).trans (ru.keepsReg (kept j hj h18 h22))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportBundleLoop
section
/-! # Scanning every retained bundle of an owned cell, including empty sections -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA

/-- Chronological memory images from the true ordered bundle section. -/
def bundleImages (l : ReportLayout) : List ReportBundle → LocalReportCursor → (ℕ → ℕ) → ℕ → ℕ
  | [],_,m => m
  | b::bs,q,m => bundleImages l bs (q.advance b) (b.image l q m)

/-- Necessary physical input ranges, stated on the explicit numeric write images. -/
def bundleInputs (w : ℕ) (l : ReportLayout) (description : ℕ) :
    List ReportBundle → LocalReportCursor → ℕ → (ℕ → ℕ) → Prop
  | [],_,_,_ => True
  | b::bs,q,p,m => b.Input (w := w) l q p description m ∧
    bundleInputs w l description bs (q.advance b) (p+6) (b.image l q m)

/-- The actual sparse loop visits each original description once and each of its
marked copies once, in the native order. -/
def bundleTicks (l : ReportLayout) : List ReportBundle → LocalReportCursor → ℕ
  | [],_ => 1
  | b::bs,q => 1+b.cost l q+bundleTicks l bs (q.advance b)

/-- Fixed compiled loop for the half-open range named by the six-word cell header. -/
theorem bundleLoop_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : ReportLayout) (description : ℕ) (bs : List ReportBundle) (q : LocalReportCursor)
    (p : ℕ) (s : Bank w) (m : Memory w)
    (ready : q.ready l p (p+6*bs.length) (readings s))
    (input : bundleInputs w l description bs q p (readings m)) :
    ∃ es t mt, Runs pub mac (.whileLt 5 6 bundleReports) s m es t mt ∧
      traceCost es ≤ bundleTicks l bs q ∧
      (bs.foldl LocalReportCursor.advance q).ready l (p+6*bs.length) (p+6*bs.length) (readings t) ∧
      readings mt=bundleImages l bs q (readings m) := by
  induction bs generalizing q p s m with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,List.foldl_nil,bundleTicks,bundleImages] at ready ⊢
    have endLoop : ¬s 5<s 6 := by
      change ¬readings s 5<readings s 6
      rw [ready.2.2.1,ready.2.2.2.1]; omega
    exact ⟨_,s,m,.whileDone endLoop,by simp [traceCost,tick,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],
      ready,rfl⟩
  | cons b bs ih =>
    have tailEnd : p+6*(b::bs).length=(p+6)+6*bs.length := by simp; omega
    have guard : s 5<s 6 := by
      change readings s 5<readings s 6
      rw [ready.2.2.1,ready.2.2.2.1,tailEnd]; omega
    obtain ⟨a,t,mt,r₁,c₁,h₁,m₁⟩ := b.runs l q p _ description pub mac s m ready input.1
    rw [tailEnd] at h₁
    obtain ⟨e,u,mu,r₂,c₂,h₂,m₂⟩ := ih (q.advance b) (p+6) t mt h₁ (m₁ ▸ input.2)
    have r := Runs.whileStep guard r₁ r₂
    refine ⟨_,u,mu,r,?_,?_,?_⟩
    · change 1+traceCost (a++e) ≤ 1+b.cost l q+bundleTicks l bs (q.advance b)
      rw [show traceCost (a++e)=traceCost a+traceCost e from VPVNP.RAMBuckets.cost_append ..]; omega
    · simpa only [List.foldl_cons,tailEnd] using h₂
    · rw [m₂,m₁,bundleImages]

/-- The global descriptor cursors are the ones used in the exact operand list. -/
theorem local_fold_global (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).toReportCursor =
      bs.foldl ReportCursor.afterBundle q.toReportCursor := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih => exact ih (q.advance b)

/-- Only actual marked copies consume the compact use tail. -/
theorem local_fold_external (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).external=q.external+(bs.map ReportBundle.useCount).sum := by
  induction bs generalizing q with
  | nil => simp
  | cons b bs ih => simp [List.foldl_cons,ih,LocalReportCursor.advance,Nat.add_assoc]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportCellPrefix
section
/-! # Preparing all actual descriptors before sampling the owned cell's reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyOperandArray

/-- The physical local state after emitting the fixed gadget count descriptors. -/
def ReportCell.localStart {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) : LocalReportCursor :=
  ⟨q.afterCounts l,c.external+c.supplied+l.gadgets*l.countWidth,
    c.privateWires+c.supplied+l.gadgets*l.countWidth,l.supplement+c.number*l.supplementStride,0⟩

/-- Exact terminal local cursors once all bundles of the cell have been visited. -/
def ReportCell.localEnd {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) : LocalReportCursor :=
  c.bundles.foldl LocalReportCursor.advance (c.localStart q)

/-- Numeric effect of the two array writes for counts and every subsequent bundle write. -/
def ReportCell.prefixImage {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (m : ℕ → ℕ) :=
  bundleImages l c.bundles (c.localStart q) ((c.countFrame q).image .count m)

/-- Every live physical input of one owned cell, including the zero-bundle case. -/
structure ReportCell.PrefixInput {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (w p description : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Public header emitted for this genuine owned cell. -/
  row : CellPacket.WordsAt m p c.headerWords
  /-- Header array and canonical count-and-use start addresses fit the machine word. -/
  headerFit : c.headerFits p w
  /-- The two actual public allocation controls used for its supplemental row stream. -/
  supplement : m (l.control+12)=l.supplement ∧ m (l.control+13)=l.supplementStride
  /-- The count pointer arrays and their updates fit. -/
  countFit : (c.countFrame q).Fits .count w
  /-- Genuine grouped physical inputs for the later bottom-bundle scan. -/
  bundles : bundleInputs w l description c.bundles (c.localStart q) (l.bundleTable+6*c.first)
    ((c.countFrame q).image .count m)

/-- Cursor state immediately before publishing the two counters and guessing the compact tail. -/
def ReportCell.prepared {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (p : ℕ) (r : Reg → ℕ) :=
  let endPtr := l.bundleTable+6*(c.first+c.bundles.length)
  (c.localEnd q).ready l endPtr endPtr r ∧ r 0=p+6 ∧ r 7=c.number ∧
    r 4=c.external+c.supplied ∧ r 8=l.supplement+c.number*l.supplementStride

/-- Tick cost of the count and variable-size use descriptor preparations in this cell. -/
def ReportCell.prefixCost {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :=
  enterCell.slots+(c.countFrame q).cost .count+bundleTicks l c.bundles (c.localStart q)

/-- Native execution of the complete owned-cell prefix, with the actual memory image and
end cursors used by the width publisher and outer branch guesses. -/
theorem ReportCell.prefix_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : ReportCursor)
    (p description : ℕ) (hs : l.stable (readings s)) (hq : q.loaded (readings s))
    (cursor : (s 0).val=p) (input : c.PrefixInput q w p description (readings m)) :
    ∃ es t mt, Runs pub mac cellPrefix s m es t mt ∧ traceCost es ≤ c.prefixCost q ∧
      c.prepared q p (readings t) ∧ readings mt=c.prefixImage q (readings m) := by
  obtain ⟨a,t₁,r₁,c₁,enter⟩ := enterCell_runs pub mac s m l c p cursor hs input.headerFit
    input.supplement.1 input.supplement.2 input.row
  obtain ⟨step,number,start,_,first,last,ext,use,sbase,supp,rows,copies⟩ := enter
  have k₁ (j : Reg) (h : enterCell.keeps j=true) : readings t₁ j=readings s j := congrArg Fin.val (r₁.keepsReg h)
  have st₁ := l.stable_after r₁ hs (by decide)
  obtain ⟨_,_,par,g,H,zero,_,_⟩ := st₁
  obtain ⟨pack,desc,refs,prior⟩ := hq
  let f := c.countFrame q
  have lf : f.Loaded (readings t₁) := ⟨par,g,H,zero,(k₁ 20 (by decide)).trans pack,copies,ext,
    (k₁ 30 (by decide)).trans desc,(k₁ 31 (by decide)).trans refs,(k₁ 32 (by decide)).trans prior⟩
  obtain ⟨b,t₂,m₂,r₂,c₂,mimg,ext₂,desc₂,ref₂,prior₂⟩ := writer_runs f .count pub mac t₁ m lf input.countFit trivial
  have k₂ (j : Reg) (h : (writer .count).keeps j=true) : readings t₂ j=readings t₁ j :=
    congrArg Fin.val (r₂.keepsReg h)
  have stop : l.bundleTable+6*(c.first+c.bundles.length)=(l.bundleTable+6*c.first)+6*c.bundles.length := by omega
  have ready : (c.localStart q).ready l (l.bundleTable+6*c.first)
      ((l.bundleTable+6*c.first)+6*c.bundles.length) (readings t₂) :=
    ⟨l.stable_after (r₁.seq r₂) hs (by decide),
    ⟨(k₂ 20 (by decide)).trans ((k₁ 20 (by decide)).trans pack),desc₂,ref₂,prior₂⟩,
    (k₂ 5 (by decide)).trans first,(k₂ 6 (by decide)).trans (last.trans stop),ext₂,
    (k₂ 24 (by decide)).trans use,(k₂ 28 (by decide)).trans supp,(k₂ 29 (by decide)).trans rows⟩
  obtain ⟨e,t,mt,r₃,c₃,ending,img⟩ := bundleLoop_runs pub mac l description c.bundles (c.localStart q)
    (l.bundleTable+6*c.first) t₂ m₂ ready (mimg ▸ input.bundles)
  have rest := r₂.seq r₃
  refine ⟨_,t,mt,r₁.seq rest,?_,?_,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost e) ≤ _
    rw [prefixCost,Nat.add_assoc]
    exact Nat.add_le_add c₁ (Nat.add_le_add c₂ c₃)
  · rw [← stop] at ending
    have k₃ (j : Reg) (h : (Code.seq (writer .count) (.whileLt 5 6 bundleReports)).keeps j=true) :
        readings t j=readings t₁ j := congrArg Fin.val (rest.keepsReg h)
    exact ⟨ending,(k₃ 0 (by decide)).trans step,(k₃ 7 (by decide)).trans number,
      (k₃ 4 (by decide)).trans start,(k₃ 8 (by decide)).trans sbase⟩
  · rw [img,mimg,ReportCell.prefixImage]

/-- The publisher derives the precise guess count by subtracting the physical first-bit
address from the advancing actual output cursor. -/
theorem ReportCell.external_end {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.localEnd q).external=c.external+c.supplied+c.tailWidth := by
  rw [localEnd,local_fold_external]
  simp [localStart,tailWidth,Nat.add_assoc]

theorem ReportCell.global_end {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.localEnd q).toReportCursor=c.after q := local_fold_global c.bundles (c.localStart q)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end
