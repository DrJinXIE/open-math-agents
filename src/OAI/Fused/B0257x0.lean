-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0242
import OAI.Fused.B0232
import OAI.Fused.B0102x1
import OAI.Fused.B0026
import OAI.Fused.B0076x4
import OAI.Fused.B0061x1
import Mathlib.Logic.Equiv.Fin.Basic
import OAI.Fused.B0243x0
import OAI.Fused.B0083
import OAI.Fused.B0235x1

-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewPhysicalVolume
section
/-! # Physical partner-rank cables in Proposition 7.2

At one initial site of one team, the ordered intervals for the actual
processor and skipped partner rank use at most four public cable records
and at most one block of bit incidences. After the epochs, each exterior
bit contributes at most one unit of intercell width regardless of which
cells received its two ends.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped Classical


variable {R r : ℕ} (literal stride link g : ℕ)

/-- Positive intervals add at most four public exterior descriptors per site and copy. -/
theorem physical_ends_per_block (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link)
    (u : Fin (R+1)) (s : ℕ) :
    (univ.filter fun x : Bool × Pieces (fieldStart (r := r) literal stride link) g link =>
      fieldBlock literal stride link g x.2 x.1 = (u,s)).card ≤ 4 := by
  exact ends_per_block (ends := physicalEnds R r) (literal := literal) (stride := stride) (link := link) (g := g)
    fits hg small u s

/-- The sum of the widths of all exterior ends at one site fits its real block. -/
theorem physical_width_per_block (fits : R*link ≤ stride) (hg : 0 < g) (u : Fin (R+1)) (s : ℕ) :
    (∑ x : {x : Bool × Pieces (fieldStart (r := r) literal stride link) g link //
      fieldBlock literal stride link g x.2 x.1 = (u,s)}, pieceWidth _ _ x.val.2) ≤ g := by
  exact width_per_block (ends := physicalEnds R r) (literal := literal) (stride := stride) (link := link) (g := g)
    fits hg u s

/-- Counting both ends of each physical exterior bit gives exactly the per-team
link incidence summed over the teams. -/
theorem twice_physical_width :
    2 * (∑ c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link, pieceWidth _ _ c) =
      (R+1)*(r*R*link) := by
  have h := Fintype.card_congr (endpointEquiv R)
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
  rw [sum_pieceWidth,Fintype.card_prod,Fintype.card_fin]
  calc
    2 * (Fintype.card (Routing.Block (R+1)) * r * link) =
      (2 * Fintype.card (Routing.Block (R+1))) * r * link := by ring
    _ = _ := by rw [h]; ring

variable {D : ℕ} {P Free : Type} {N : Network D P (fun _ => 1)}
variable (B : Bundle N Free (Pieces (fieldStart (R := R) (r := r) literal stride link) g link)
    (pieceWidth _ _))

/-- Exact bound on the two kinds of exterior cable records at a concrete initial
block, even when the endpoint carrying the corresponding fine input is renamed. -/
theorem Bundle.physical_endRecords (block : N.Site → Fin (R+1) × ℕ)
    (stored : ∀ c a, block (B.endpoint c a) = fieldBlock literal stride link g c a)
    (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link) (u : Fin (R+1)) (s : ℕ)
    (expanded : Bool) :
    B.endRecords expanded (fun v => block v = (u,s)) ≤ 4 + if expanded then g else 0 := by
  let A := Bool × Pieces (fieldStart (R := R) (r := r) literal stride link) g link
  let pred (x : A) := fieldBlock literal stride link g x.2 x.1 = (u,s)
  have he : B.endRecords expanded (fun v => block v = (u,s)) =
      ∑ x : {x : A // pred x}, recordCost expanded (pieceWidth _ _ x.val.2) := by
    unfold Bundle.endRecords testedWidth
    simp only [stored]
    rw [← sum_filter]
    apply sum_subtype (p := pred)
    intro x
    simp only [mem_filter,mem_univ,true_and,pred]
  have hc := physical_ends_per_block (r := r) literal stride link g fits hg small u s
  have hw := physical_width_per_block (r := r) literal stride link g fits hg u s
  rw [he]
  have hn : Fintype.card {x : A // pred x} ≤ 4 := by simpa only [Fintype.card_subtype] using hc
  cases expanded
  · change (∑ _ : {x : A // pred x}, (1 : ℕ)) ≤ 4 + 0
    simpa only [sum_const,card_univ,nsmul_one,Nat.cast_id,Nat.add_zero] using hn
  · change (∑ x : {x : A // pred x}, (1 + pieceWidth _ _ x.val.2)) ≤ 4 + g
    rw [sum_add_distrib,sum_const,card_univ,nsmul_one,Nat.cast_id]
    exact Nat.add_le_add hn hw

/-- When the shortened internal cables fit the normalized budget and each team's
physical exterior incidence fits `X₀`, all intercell cables fit the bound of
Proposition 7.2(i). -/
theorem Bundle.physical_intercell_le {C : Type*} (cell : N.Site → C) (X₀ : ℕ)
    (inside : intercellWidth N cell ≤ (R+1)*X₀) (exterior : r*R*link ≤ X₀) :
    intercellWidth B.layout cell ≤ 2*(R+1)*X₀ := by
  have h := twice_physical_width (R := R) (r := r) literal stride link g
  have hb := Nat.mul_le_mul_left (R+1) exterior
  have hi := B.intercell_le cell
  rw [show 2*(R+1)*X₀ = 2*((R+1)*X₀) by ring]
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewGlobalRecords
section
/-! # Total number of live exterior cable descriptors

The half-open address ranges of all processors fit inside the initial site
blocks. Counting the records in each block counts every occupied interval
twice, once at each of its ordered ends.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {R r : ℕ} (literal stride link g : ℕ)

/-- The site block of each stored end exists inside the public array of sites. -/
theorem fieldBlock_lt (V : ℕ) (hg : 0 < g) (fit : literal + R*link ≤ stride) (room : r*stride ≤ V*g)
    (c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link) (a : Bool) :
    (fieldBlock literal stride link g c a).2 < V := by
  let j : Fin (pieceWidth _ _ c) := ⟨0,pieceWidth_pos _ _ c⟩
  rw [fieldBlock_bit literal stride link g c a j]
  apply (Nat.div_lt_iff_lt_mul hg).mpr
  have h₁ := Nat.mul_le_mul_right link (Nat.succ_le_of_lt (fieldRank c.1.1 a).isLt)
  have h₂ := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt c.1.2.isLt)
  have h₃ := (pieceOffset _ _ c j).isLt
  rw [Nat.succ_mul] at h₁ h₂
  omega

/-- The true number of occupied cable intervals is at most twice the total
number of initial sites across the teams. -/
theorem physical_pieces_le (V : ℕ) (hg : 0 < g) (small : g ≤ link) (fit : literal + R*link ≤ stride)
    (room : r*stride ≤ V*g) :
    Fintype.card (Pieces (fieldStart (R := R) (r := r) literal stride link) g link) ≤ 2*((R+1)*V) := by
  let C := Pieces (fieldStart (R := R) (r := r) literal stride link) g link
  let addr (x : Bool × C) := fieldBlock literal stride link g x.2 x.1
  let loc (x : Bool × C) : Fin (R+1) × Fin V :=
    ((addr x).1,⟨(addr x).2,fieldBlock_lt _ _ _ _ V hg fit room x.2 x.1⟩)
  have iff (x : Bool × C) (y : Fin (R+1) × Fin V) : loc x = y ↔ addr x = (y.1,y.2.val) := by
    constructor
    · rintro rfl; rfl
    · intro h
      have ht := congrArg Prod.fst h
      have hs := congrArg Prod.snd h
      exact Prod.ext ht (Fin.ext hs)
  have hs (y : Fin (R+1) × Fin V) : (univ.filter fun x => loc x = y).card ≤ 4 := by
    simp only [iff]
    exact physical_ends_per_block (r := r) literal stride link g (by omega) hg small y.1 y.2.val
  have h : (∑ y : Fin (R+1) × Fin V, (univ.filter fun x => loc x = y).card) = 2*Fintype.card C := by
    simpa using sum_card_fiberwise_eq_card_filter (univ : Finset (Bool × C)) univ loc
  have hz := sum_le_sum fun y (_ : y ∈ univ) => hs y
  rw [h] at hz
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hz
  change Fintype.card C ≤ _
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewScale
section
/-! # Exterior interval widths for the actual initial product cover

For the team count and initial depth chosen in §7.1, a consecutive site
block fits inside either the literal or a single physical exterior field.
The threshold is uniform over every positive processor count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Filter Packing TeamScales Crossing
open scoped Classical

variable (I : Type) [Fintype I] [Nonempty I]

private theorem eventually_blockWidth (e : ℝ) (he : 1/10 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      blockWidth (r*n) V ≤ width n e := by
  let F := CoverScale.factor I
  have hF : 0 < (F : ℝ) := by exact_mod_cast (zero_lt_one.trans (CoverScale.one_lt_factor I))
  have hslack := eventually_le_rounded_width he (by linarith) (show (0 : ℝ) < 1 by norm_num) (F : ℝ)
  have hbase := eventually_rpow_gap (show (0 : ℝ) < 9/10 by norm_num) (CoverScale.sites I 1 : ℝ)
  filter_upwards [hslack,hbase,eventually_ge_atTop 1] with n hw hb hn
  simp only [one_mul] at hw
  simp only [Real.rpow_zero,mul_one] at hb
  intro r hr V
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hb' := hb.trans (le_mul_of_one_le_left (Real.rpow_nonneg hn'.le _) hr')
  have hv := (CoverScale.initial_sites I hb').1
  change (r : ℝ)*(n : ℝ)^(9/10 : ℝ)/F < (V : ℝ) at hv
  have hV : 0 < V := Fintype.card_pos
  apply (ceilDiv_le_iff_le_mul hV).mpr
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [Nat.cast_mul]
  calc
    (r : ℝ)*n = ((r : ℝ)*(n : ℝ)^(9/10 : ℝ)/F) * ((F : ℝ)*(n : ℝ)^(1/10 : ℝ)) := by
      rw [div_mul_eq_mul_div,mul_div_assoc]
      field_simp
      rw [← Real.rpow_add hn']
      norm_num
    _ ≤ (V : ℝ)*(width n e : ℝ) := mul_le_mul hv.le hw (by positivity) (by positivity)

/-- Uniform site-block hypotheses for the exact ceiling allocation, for either
all processor slots or any positive retained prefix no larger than `r*n`. -/
theorem eventually_block_fields {α τ : ℝ} {K : ℕ} (hα : 0 < α) (hα' : α < 1/1000)
    (hτ : 0 ≤ τ) (hτ' : τ < α/100) (hK : 1 ≤ K) (fan : τ * Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → ∀ slots : ℕ, 0 < slots → slots ≤ r*n →
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      let g := blockWidth slots V
      0 < g ∧ slots ≤ V*g ∧ g ≤ literal α n ∧ g ≤ link (τ/5) (teams α τ K n) n := by
  have hlit := eventually_blockWidth I (1-α/3) (by linarith)
  have hext := eventually_blockWidth I (1-τ/5-2*α) (by linarith)
  have ht := eventually_many_teams hα τ hK 1
  filter_upwards [hlit,hext,ht,eventually_ge_atTop 1] with n h₁ h₂ ht hn
  intro r hr slots hs hslots V g
  have hv : 0 < V := Fintype.card_pos
  have hroom : slots ≤ V*g := (ceilDiv_le_iff_le_mul hv).mp le_rfl
  have hg : 0 < g := by
    by_contra! hz
    rw [Nat.le_zero.mp hz,mul_zero] at hroom
    omega
  have htotal : r*n ≤ V*blockWidth (r*n) V := (ceilDiv_le_iff_le_mul hv).mp le_rfl
  have hmono : g ≤ blockWidth (r*n) V := (ceilDiv_le_iff_le_mul hv).mpr (hslots.trans htotal)
  refine ⟨hg,hroom,hmono.trans (h₁ r hr),?_⟩
  exact hmono.trans ((h₂ r hr).trans (link_lower hn ht (teams_le hK hn hτ fan)))

/-- Exterior field widths from the manuscript's floor division automatically
meet the per-team incidence bound used in the sewn intercell estimate. -/
theorem physical_exterior_le (ξ : ℝ) (R r n : ℕ) :
    r*R*link ξ (R+1) n ≤ exterior ξ r n := by
  simpa only [exterior,Nat.add_sub_cancel,Nat.mul_assoc] using
    Nat.mul_le_mul_left r (exterior_links_le ξ (R+1) n)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewFourSlot
section
/-! # Inverse addresses in the four-slot exterior directory

An occupied interval selects one of the two probes in the low team's
site block and one of the two possible blocks at the high team. Reading
that address recovers its physical team, processor, field rank, remote
block, starting offset and width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

open scoped Classical

variable {R r literal stride link g : ℕ}
private abbrev C := Pieces (fieldStart (R := R) (r := r) literal stride link) g link

/-- The first probe owns a repeated local field. -/
def rightProbe (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) : Bool :=
  let A := fieldStart literal stride link c.1 false
  decide (¬(A ≤ c.2.val.1*g ∧ c.2.val.1*g < A+link))

/-- The first block at the partner is measured from the local clipped field start. -/
def remoteBase (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) : ℕ :=
  let A := fieldStart literal stride link c.1 false
  let B := fieldStart literal stride link c.1 true
  (B+(c.2.val.1*g-A))/g

/-- The other selector distinguishes the two possible blocks at the partner. -/
def nextBlock (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) : Bool :=
  decide (c.2.val.2 ≠ remoteBase c)

/-- Addresses are allocated at the low team and at the initial block of that end. -/
def index (V : ℕ) (hg : 0 < g) (fit : literal+R*link ≤ stride) (room : r*stride ≤ V*g)
    (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) :
    Fin (R+1) × Fin V × (Bool × Bool) :=
  (c.1.1.val.1,⟨c.2.val.1,fieldBlock_lt _ _ _ _ V hg fit room c false⟩,rightProbe c,nextBlock c)

private theorem lowRanks (b : Routing.Block (R+1)) :
    b.val.1.val ≤ (fieldRank b false).val ∧
      (fieldRank b false).val+1 = b.val.2.val ∧ (fieldRank b true).val = b.val.1.val := by
  have h : b.val.1.val < b.val.2.val := b.property
  change b.val.1.val ≤ (if b.val.2.val < b.val.1.val then b.val.2.val else b.val.2.val-1) ∧
    (if b.val.2.val < b.val.1.val then b.val.2.val else b.val.2.val-1)+1 = b.val.2.val ∧
    (if b.val.1.val < b.val.2.val then b.val.1.val else b.val.1.val-1) = b.val.1.val
  rw [ite_eq_right (not_lt_of_gt h),ite_eq_left h]
  omega

variable (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g))

/-- Reading the inverse address gives exactly the nonempty, ordered physical
cable interval, including its two actual endpoint names. -/
theorem row_index (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride) :
    row R r literal stride link g c.1.1.val.1.val c.2.val.1 (rightProbe c) (nextBlock c) =
      ⟨true,c.1.2.val,(fieldRank c.1.1 false).val,c.1.1.val.2.val,c.2.val.2,
        (pieceBounds _ _ c).1,pieceWidth _ _ c⟩ := by
  let A := fieldStart literal stride link c.1 false
  let B := fieldStart literal stride link c.1 true
  let i := pieceOffset _ _ c ⟨0,pieceWidth_pos _ _ c⟩
  have h := pieceOffset_blocks _ _ c ⟨0,pieceWidth_pos _ _ c⟩
  have hl := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  change (A+i.val)/g = c.2.val.1 at hl
  change (B+i.val)/g = c.2.val.2 at hr
  let x := c.2.val.1*g + if rightProbe c then g-1 else 0
  have hm : A ≤ x ∧ x < A+link := probe_mem hg small i.isLt hl
  have hd := decode_probe c.1.2 (fieldRank c.1.1 false) x (hg.trans_le small) fit hm
  have ho := remote_eq (B := B) hg hl
  rw [hr] at ho
  change c.2.val.2 = remoteBase c ∨ c.2.val.2 = remoteBase c+1 at ho
  have hnext : remoteBase c+(nextBlock c).toNat = c.2.val.2 := by
    rcases ho with h | h
    · simp [nextBlock,h]
    · simp [nextBlock,h]
  obtain ⟨hu,hpartner,hother⟩ := lowRanks c.1.1
  have hA : c.1.2.val*stride+literal+(fieldRank c.1.1 false).val*link = A := rfl
  have hB : c.1.2.val*stride+literal+c.1.1.val.1.val*link = B := by
    change _ = c.1.2.val*stride+literal+(fieldRank c.1.1 true).val*link
    rw [hother]
  have dup : rightProbe c = false ∨ ¬(A ≤ c.2.val.1*g ∧ c.2.val.1*g < A+link) := by
    by_cases hit : A ≤ c.2.val.1*g ∧ c.2.val.1*g < A+link
    · exact Or.inl (decide_eq_false (not_not_intro hit))
    · exact Or.inr hit
  have hremote : (B+(c.2.val.1*g-A))/g + (nextBlock c).toNat = c.2.val.2 := hnext
  have hcut := bounds_piece c
  change bounds A B g link c.2.val.1 c.2.val.2 = pieceBounds _ _ c at hcut
  have hwidth := pieceWidth_eq_bounds _ _ hg c
  have hpos := pieceWidth_pos _ _ c
  have hlt : (pieceBounds _ _ c).1 < (pieceBounds _ _ c).2 := by omega
  dsimp only [x] at hd
  dsimp only [row]
  simp only [hd.1,hd.2.2,hA,hB,hremote,hcut,hd.2.1,hu,dup,hlt,c.1.2.isLt,(fieldRank c.1.1 false).isLt,
    hpartner,← hwidth,true_and,decide_true]

/-- Two live intervals cannot occupy the same address, even when some of the
four padded candidates are empty. -/
theorem index_injective (V : ℕ) (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride)
    (room : r*stride ≤ V*g) :
    Function.Injective (index (R := R) (r := r) V hg fit room) := by
  intro a b h
  have ht := congrArg (fun x : Fin (R+1) × Fin V × (Bool × Bool) => x.1) h
  have hs := congrArg (fun x : Fin (R+1) × Fin V × (Bool × Bool) => x.2.1.val) h
  have he := congrArg (fun x : Fin (R+1) × Fin V × (Bool × Bool) =>
    row R r literal stride link g x.1.val x.2.1.val x.2.2.1 x.2.2.2) h
  change row _ _ _ _ _ _ a.1.1.val.1.val a.2.val.1 (rightProbe a) (nextBlock a) =
    row _ _ _ _ _ _ b.1.1.val.1.val b.2.val.1 (rightProbe b) (nextBlock b) at he
  rw [row_index a hg small fit,row_index b hg small fit] at he
  have hproc := congrArg Row.proc he
  have hpartner := congrArg Row.partner he
  have hremote := congrArg Row.remote he
  rcases a with ⟨⟨⟨⟨u,v⟩,hu⟩,i⟩,⟨⟨s,t⟩,h₁⟩⟩
  rcases b with ⟨⟨⟨⟨u',v'⟩,hv⟩,j⟩,⟨⟨s',t'⟩,h₂⟩⟩
  change u = u' at ht
  change s = s' at hs
  change t = t' at hremote
  change v.val = v'.val at hpartner
  change i.val = j.val at hproc
  obtain rfl := Fin.ext hpartner
  obtain rfl := Fin.ext hproc
  subst u'; subst s'; subst t'
  rfl

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewFourSlotLive
section
/-! # The live four-slot addresses are exactly the occupied exterior intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

open Finset

variable {R r literal stride link g V : ℕ}

/-- Every positive row decoded at a padded four-slot address is the genuine
ordered interval between its two actual team blocks, and encodes back to
the same address. -/
theorem exists_index_of_live (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride)
    (room : r*stride ≤ V*g) (team : Fin (R+1)) (site : Fin V) (right next : Bool)
    (live : (row R r literal stride link g team.val site.val right next).live = true) :
    ∃ c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link,
      index V hg fit room c = (team,site,right,next) := by
  let base := site.val*g
  let x := base + if right then g-1 else 0
  let p := x/stride
  let col := x%stride
  let k := (col-literal)/link
  let A := p*stride+literal+k*link
  let B := p*stride+literal+team.val*link
  let firstRemote := (B+(base-A))/g
  let m := firstRemote+next.toNat
  let cut := bounds A B g link site.val m
  change decide (p<r ∧ literal≤col ∧ k<R ∧ team.val≤k ∧
    (right=false ∨ ¬(A≤base ∧ base<A+link)) ∧ cut.1<cut.2) = true at live
  obtain ⟨hp,hl,hk,ht,hdup,hcut⟩ := of_decide_eq_true live
  let high : Fin (R+1) := ⟨k+1,by omega⟩
  let b : Routing.Block (R+1) := ⟨(team,high),show team.val < k+1 by omega⟩
  let f : Routing.Block (R+1) × Fin r := (b,⟨p,hp⟩)
  have loRank : (fieldRank b false).val = k := by
    change (if high.val < team.val then high.val else high.val-1) = k
    dsimp [high]
    rw [ite_eq_right (by omega)]
  have hiRank : (fieldRank b true).val = team.val := by
    change (if team.val < high.val then team.val else team.val-1) = team.val
    rw [ite_eq_left (show team.val < high.val from b.property)]
  let st := fieldStart (R := R) (r := r) literal stride link
  have hA : st f false = A := by
    change p*stride+literal+(fieldRank b false).val*link = _
    rw [loRank]
  have hB : st f true = B := by
    change p*stride+literal+(fieldRank b true).val*link = _
    rw [hiRank]
  have bitLt : cut.1 < link := hcut.trans_le (Nat.min_le_left _ _)
  let bit : Fin link := ⟨cut.1,bitLt⟩
  have hpair : blockPair st g f bit = (site.val,m) := by
    have h := (mem_bounds_iff (A := A) (B := B) (s := site.val) (t := m) hg bitLt).mp ⟨le_rfl,hcut⟩
    simpa only [blockPair,hA,hB,bit] using Prod.ext h.1 h.2
  let c : Pieces st g link := ⟨f,⟨(site.val,m),mem_image.mpr ⟨bit,mem_univ _,hpair⟩⟩⟩
  have hraw : A ≤ x ∧ x < A+link := mem_decoded (hg.trans_le small) hl
  have hright : rightProbe c = right := by
    change decide (¬(st f false ≤ base ∧ base < st f false+link)) = right
    rw [hA]
    cases right
    · have hx : x = base := by simp [x]
      rw [hx] at hraw
      simp [hraw]
    · have hn : ¬(A≤base ∧ base<A+link) := hdup.resolve_left (by decide)
      simp [hn]
  have hbase : remoteBase c = firstRemote := by
    change (st f true+(site.val*g-st f false))/g = _
    rw [hA,hB]
  have hnext : nextBlock c = next := by
    change decide (m ≠ remoteBase c) = next
    rw [hbase]
    cases next <;> simp [m]
  refine ⟨c,?_⟩
  change (team,site,rightProbe c,nextBlock c) = _
  rw [hright,hnext]

/-- The four-slot reader's live flag recognizes exactly the image of the injective
address map of occupied intervals. -/
theorem row_live_iff (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride)
    (room : r*stride ≤ V*g) (x : Fin (R+1) × Fin V × (Bool × Bool)) :
    (row R r literal stride link g x.1.val x.2.1.val x.2.2.1 x.2.2.2).live = true ↔
      ∃ c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link, index V hg fit room c = x := by
  constructor
  · exact exists_index_of_live hg small fit room x.1 x.2.1 x.2.2.1 x.2.2.2
  · rintro ⟨c,rfl⟩
    exact congrArg Row.live (row_index c hg small fit)

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewOrdinal
section
/-! # Stable public row ordinals of all four-slot exterior cable candidates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

/-- The two probe bits are stored in high/low order. -/
def bitPair : Bool × Bool ≃ Fin 4 :=
  (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv

/-- Row-major ordering with the team varying slowest and the probe bits fastest. -/
def slotOrdinal (teams sites : ℕ) : (Fin teams × Fin sites × (Bool×Bool)) ≃ Fin (4*teams*sites) :=
  (((Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) bitPair).trans finProdFinEquiv)).trans
    finProdFinEquiv).trans (finCongr (by ring)))

/-- Numeric form of the stable ordinal. -/
theorem slotOrdinal_val {teams sites : ℕ} (u : Fin teams) (s : Fin sites) (a b : Bool) :
    (slotOrdinal teams sites (u,s,a,b)).val = (u.val*sites+s.val)*4 + 2*a.toNat + b.toNat := by
  cases a <;> cases b <;> change _ + (sites*4)*u.val = _ <;>
    simp [bitPair,finTwoEquiv,finProdFinEquiv] <;> ring

/-- The stable exterior directory is appended after the fixed old cable rectangle. -/
def appendedSlot (old teams sites : ℕ) (x : Fin teams × Fin sites × (Bool×Bool)) : Fin (old+4*teams*sites) :=
  Fin.natAdd old (slotOrdinal teams sites x)

/-- Decoding by quotient and remainder returns the original team, site and both probes. -/
theorem appendedSlot_decode (old : ℕ) {teams sites : ℕ} (u : Fin teams) (s : Fin sites) (a b : Bool) :
    let idx := (appendedSlot old teams sites (u,s,a,b)).val - old
    idx/4/sites = u.val ∧ idx/4%sites = s.val ∧ idx%4/2 = a.toNat ∧ idx%4%2 = b.toNat := by
  have hs : 0 < sites := Nat.zero_lt_of_lt s.isLt
  dsimp only
  have addr : (appendedSlot old teams sites (u,s,a,b)).val = old+(slotOrdinal teams sites (u,s,a,b)).val := rfl
  rw [addr,Nat.add_sub_cancel_left,slotOrdinal_val]
  have digit : 2*a.toNat+b.toNat < 4 := by cases a <;> cases b <;> decide
  have parts : (2*a.toNat+b.toNat)/2 = a.toNat ∧ (2*a.toNat+b.toNat)%2 = b.toNat := by
    cases a <;> cases b <;> decide
  rw [Nat.add_assoc,Nat.mul_comm _ 4,Nat.mul_comm u.val sites]
  simp only [Nat.mul_add_div (by decide : 0 < 4),Nat.div_eq_of_lt digit,Nat.add_zero,
    Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt digit,Nat.mul_add_div hs,Nat.div_eq_of_lt s.isLt,Nat.mod_eq_of_lt s.isLt,
    parts.1,parts.2,true_and]

/-- Each physical nonempty interval has its actual unique row in the appended
directory. All reserved probe positions fit even when no interval occupies them. -/
def pieceOrdinal {R r literal stride link g : ℕ} (old sites : ℕ) (hg : 0 < g)
    (small : g ≤ link) (fit : literal+R*link ≤ stride) (room : r*stride ≤ sites*g) :
    Pieces (fieldStart (R := R) (r := r) literal stride link) g link ↪ Fin (old+4*(R+1)*sites) where
  toFun c := appendedSlot old (R+1) sites (index sites hg fit room c)
  inj' := by
    intro a b eq
    apply index_injective sites hg small fit room
    apply (slotOrdinal (R+1) sites).injective
    apply Fin.ext
    have h := congrArg Fin.val eq
    change old+_ = old+_ at h
    exact Nat.add_left_cancel h

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSourceTableBounds
section
/-! # Fixed local table sizes of the actual finite-field and crossing boxes

The high-degree polynomial used to print an individual factor is applied to
its local tuple. The degree-three input sites have at most eight entries, and
the paid crossing bank uses the fixed lane dimension of its chosen template.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory

open Crossing CellSparse
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Fintype F]

/-- The finite-field row reader emitted by a degree-three original site has
at most eight key wires and eight actual stored scalar IDs. -/
theorem factor_tableBound (table : N.Tables F) (s : N.Site) (h : Fintype.card (Lane N s) ≤ 3) :
    (factor N table s).TableBound 8 := by
  obtain ⟨ha,hr⟩ := literal_size N table s h
  exact ⟨ha.trans (by decide),hr⟩

/-- The actual scalar fields of a finite-field leaf lie in the fixed one-copy
wire and field enumerations. -/
theorem factor_fields (table : N.Tables F) (s : N.Site) {U : ℕ}
    (h : Fintype.card (Lane N s) ≤ 3) (h₈ : 8 ≤ U)
    (hw : Fintype.card (Wire N) ≤ U) (hf : Fintype.card F ≤ U) :
    Packet.FactorFields (factor N table s) U := by
  obtain ⟨ha,hr⟩ := literal_size N table s h
  refine ⟨⟨⟨ha.trans (by omega),hr.trans h₈⟩,?_⟩,?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact ((wireNumber N (wire N s ((Fintype.equivFin (Lane N s)).symm j))).isLt.le).trans hw
  · intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact ((Fintype.equivFin F (row N table s j.val)).isLt.le).trans hf

namespace Copies

/-- Every stored factor in the actual bottom-bundle packet is a degree-three
input-site table. Multiplicity and stride do not affect this assertion. -/
theorem stored_tableBound (sites : List N.Site) (table : N.Tables F) (copies w : ℕ)
    (h : ∀ s ∈ sites, Fintype.card (Lane N s) ≤ 3) :
    ∀ fs ∈ (directory N sites table copies w).boxes, ∀ f ∈ fs, f.TableBound 8 := by
  intro fs hs f hf
  change fs ∈ [sites.map (factor N table)] at hs
  rw [List.mem_singleton] at hs
  subst fs
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hf
  exact factor_tableBound N table s (h s hs)

/-- A concrete upper bound for every scalar in the encoded finite-field
bottom-bundle packet, including all report-bit addresses. -/
noncomputable def rawLimit (sites : List N.Site) (copies w privateWires : ℕ) (F : Type*) [Fintype F] :=
  privateWires + sites.length + copies + Fintype.card (Wire N) + Fintype.card F + w +
    width N copies + Fintype.card F*w + 8

/-- The actual sparse packet meets the raw field bound, with the complete
original data stored once even for an empty or zero-copy bundle. -/
theorem rawFields (sites : List N.Site) (table : N.Tables F) (copies w privateWires : ℕ)
    (h : ∀ s ∈ sites, Fintype.card (Lane N s) ≤ 3) :
    Packet.RawFields (directory N sites table copies w) privateWires (rawLimit N sites copies w privateWires F) := by
  let U := rawLimit N sites copies w privateWires F
  have h₈ : 8 ≤ U := by dsimp [U,rawLimit]; omega
  have hw : Fintype.card (Wire N) ≤ U := by dsimp [U,rawLimit]; omega
  have hf : Fintype.card F ≤ U := by dsimp [U,rawLimit]; omega
  refine ⟨by dsimp [rawLimit]; omega, ?_, ?_, ?_, ?_⟩
  · simp only [directory,List.length_cons,List.length_nil,List.length_ofFn]
    exact ⟨by omega,by omega,hf⟩
  · intro fs hs
    change fs ∈ [sites.map (factor N table)] at hs
    rw [List.mem_singleton] at hs
    subst fs
    refine ⟨by simp only [List.length_map]; dsimp [rawLimit]; omega,?_⟩
    intro f hmem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hmem
    exact factor_fields N table s (h s hs) h₈ hw hf
  · intro r hr
    change r ∈ [.box 0 0 copies (Fintype.card (Wire N))] at hr
    rw [List.mem_singleton] at hr
    subst r
    exact ⟨trivial,Nat.zero_le _,Nat.zero_le _,by dsimp [rawLimit]; omega,hw⟩
  · intro bs hb
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hb
    refine ⟨by simp only [List.length_ofFn]; dsimp [rawLimit]; omega,?_⟩
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    have ht := claimAddress_lt N copies w v i
    dsimp [rawLimit]
    omega

end Copies
end FieldDirectory

namespace Crossing.CellBox

open CellSparse

variable {D d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

omit [Fintype P] in
/-- A fixed paid crossing template uses at most the larger of its lane count
and its complete one-copy table of binary entries. -/
theorem factor_tableBound (N : Network D P bits) (id : N.Tables ℕ) (v : N.Site)
    (order : Lane N v ≃ Fin d) (addr : Fin d → ℕ) :
    (factor N id v order addr).TableBound (max d (2^d)) := by
  simp only [factor,Factor.TableBound,rows,List.length_ofFn]
  exact ⟨le_max_left ..,le_max_right ..⟩

omit [Fintype P] in
/-- The sparse crossing bank stores exactly one fixed-arity private factor. -/
theorem bank_stored_tableBound {A : ℕ} (N : Fin A → Network D P bits) (p : Fin A → ℕ)
    (a : Fin A) (v : (N a).Site) (order : Lane (N a) v ≃ Fin d) (id : ∀ t, (N t).Tables ℕ) :
    ∀ fs ∈ (bankDirectory N p a v order id).boxes, ∀ f ∈ fs, f.TableBound (max d (2^d)) := by
  intro fs hfs f hf
  simp only [bankDirectory,directory,List.mem_singleton] at hfs
  subst fs
  rw [List.mem_singleton] at hf
  subst f
  exact factor_tableBound _ _ _ _ _

end Crossing.CellBox

end BorderVNP
end Computability
end OAI
end
