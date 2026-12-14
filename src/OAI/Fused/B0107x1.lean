-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0107x0
import OAI.Fused.B0061x1
import OAI.Fused.B0076x4

-- SOURCE OAI.Computability.BorderVNP.TransmissionDataKeys
section
/-! # Recovering populated data candidates from destination keys and lanes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open private inside quotient from OAI.Fused.B0107x0
open private liveReencode from OAI.Fused.B0107x0

/-- A destination word names a private description, or a site in a team's live copy. -/
abbrev Layout.DestinationKey (d : Layout) := Fin d.entries ⊕ (Fin d.teams × Fin d.sites)

/-- Number of genuine lanes in the destination word. -/
def Layout.keyWidth (d : Layout) : d.DestinationKey → ℕ
  | .inl _ => d.description
  | .inr _ => d.block

/-- The two physical placement directories interpreted at the typed destination word. -/
def Layout.keyPlacement (d : Layout) (pp lp : ℕ → ℕ × ℕ) : d.DestinationKey → ℕ × ℕ
  | .inl j => pp j.val
  | .inr (t,s) => lp (t.val*d.sites+s.val)

/-- A placement-independent word together with a lane strictly within that word. -/
abbrev Layout.DestinationSlot (d : Layout) := (key : d.DestinationKey) × Fin (d.keyWidth key)

/-- A bit in the raw public candidate enumeration. Empty slices contribute no bits. -/
abbrev Layout.CandidateBit (d : Layout) (pp lp : ℕ → ℕ × ℕ) :=
  (i : Fin d.candidates) × Fin (d.row pp lp i).width

/-- Bounds for recovering a source processor and field from its destination site and lane. -/
structure Layout.DestinationBounds (d : Layout) : Prop where
  /-- Nonempty processor tails for private data. -/
  tail : 0 < d.literal/2
  /-- Nonempty site blocks. -/
  block : 0 < d.block
  /-- At least one processor per team. -/
  processors : 0 < d.processors
  /-- An ordinary literal and at most one extra pin field per processor. -/
  fields : d.fields ≤ 2
  /-- A team's processor slots fit its sequence of site blocks. -/
  room : d.processors*d.stride ≤ d.sites*d.block

/-- Recover the raw candidate and within-row offset from the logical destination word
and its lane. No final cell number or slot base is consulted. -/
def Layout.recoverDestination (d : Layout) : d.DestinationSlot → ℕ × ℕ
  | ⟨.inl j, lane⟩ =>
    let start := j.val*d.description
    let pos := start+lane.val
    let k := pos/(d.literal/2)-start/(d.literal/2)
    (privateIndex j k,pos-(slice start d.description (d.literal/2) k).1)
  | ⟨.inr (t,site), lane⟩ =>
    let pos := site.val*d.block+lane.val
    let p := pos/d.stride
    let spacing := d.literal+(d.teams-1)*d.link
    let f := (pos%d.stride)/spacing
    let start := p*d.stride+f*spacing
    let k := site.val-start/d.block
    (d.liveIndex t p f k,pos-(slice start d.literal d.block k).1)

private theorem private_slot (d : Layout) (bounds : d.DestinationBounds) (j : Fin d.entries)
    (k : Fin 2) (e : ℕ) (he : e < (slice (j.val*d.description) d.description (d.literal/2) k).2) :
    ∃ x : d.DestinationSlot, d.recoverDestination x = (privateIndex j k,e) ∧ ∀ pp lp,
      (d.privateRow pp j k).cell = (d.keyPlacement pp lp x.1).1 ∧
      (d.privateRow pp j k).slot+e = (d.keyPlacement pp lp x.1).2+x.2.val := by
  let start := j.val*d.description
  let sl := slice start d.description (d.literal/2) k
  let pos := sl.1+e
  obtain ⟨lo,hi,blo,bhi⟩ := inside he
  have le : start ≤ sl.1 := le_max_left ..
  have lane : pos-start < d.description := by change pos < start+d.description at hi; omega
  let x : d.DestinationSlot := ⟨.inl j,⟨pos-start,lane⟩⟩
  have back : start+(pos-start) = pos := by change start ≤ pos at lo; omega
  have block : pos/(d.literal/2) = start/(d.literal/2)+k.val := quotient bounds.tail blo bhi
  refine ⟨x,?_,fun pp lp => ⟨rfl,?_⟩⟩
  · let raw := start+(pos-start)
    let step := raw/(d.literal/2)-start/(d.literal/2)
    have hs : step = k.val := by simp only [step,raw,back,block,Nat.add_sub_cancel_left]
    change (privateIndex j step,raw-(slice start d.description (d.literal/2) step).1) = _
    rw [hs,show raw = pos from back]
    change (_,pos-sl.1) = _
    simp only [pos,Nat.add_sub_cancel_left]
  · change (pp j).2+(sl.1-start)+e = (pp j).2+(pos-start)
    dsimp only [pos]; omega

private theorem live_slot (d : Layout) (bounds : d.DestinationBounds) (t : Fin d.teams)
    (p : Fin d.processors) (f : Fin d.fields) (k : Fin (d.literal/d.block+2)) (e : ℕ)
    (he : e < (slice (p.val*d.stride+f.val*(d.literal+(d.teams-1)*d.link)) d.literal d.block k).2) :
    ∃ x : d.DestinationSlot, d.recoverDestination x = (d.liveIndex t p f k,e) ∧ ∀ pp lp,
      (d.liveRow lp t p f k).cell = (d.keyPlacement pp lp x.1).1 ∧
      (d.liveRow lp t p f k).slot+e = (d.keyPlacement pp lp x.1).2+x.2.val := by
  let spacing := d.literal+(d.teams-1)*d.link
  let start := p.val*d.stride+f.val*spacing
  let sl := slice start d.literal d.block k
  let pos := sl.1+e
  let site := start/d.block+k.val
  have ⟨lo,hi,blo,bhi⟩ : start ≤ pos ∧ pos < start+d.literal ∧
      site*d.block ≤ pos ∧ pos < site*d.block+d.block := inside he
  have span : f.val*spacing+d.literal ≤ d.stride := by
    have hf := f.isLt
    have lim := bounds.fields
    have cases : f.val = 0 ∧ (d.fields = 1 ∨ d.fields = 2) ∨ f.val = 1 ∧ d.fields = 2 := by omega
    rcases cases with ⟨h,h'|h'⟩ | ⟨h,h'⟩ <;> simp only [h,h',Layout.stride,spacing,zero_mul,zero_add,
      one_mul,Nat.two_mul] <;> omega
  change p.val*d.stride+f.val*spacing ≤ pos at lo
  change pos < p.val*d.stride+f.val*spacing+d.literal at hi
  change site*d.block ≤ pos at blo
  change pos < site*d.block+d.block at bhi
  have pHi : pos < p.val*d.stride+d.stride := by omega
  have pLo : p.val*d.stride ≤ pos := (Nat.le_add_right ..).trans lo
  have pIdx : pos/d.stride = p.val := quotient (by omega) pLo pHi
  have offset : pos % d.stride = pos-p.val*d.stride := by
    have h := Nat.div_add_mod' pos d.stride
    rw [pIdx] at h
    omega
  have fIdx : pos % d.stride / spacing = f.val := by
    rw [offset]
    apply quotient (by dsimp only [spacing]; have := bounds.tail; omega)
    · omega
    · have : d.literal ≤ spacing := Nat.le_add_right ..
      omega
  have extent : pos < d.sites*d.block :=
    (pHi.trans_le (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right d.stride p.isLt)).trans_le bounds.room
  have siteFit : site < d.sites := (Nat.mul_lt_mul_right bounds.block).mp (blo.trans_lt extent)
  have lane : pos-site*d.block < d.block := by omega
  let x : d.DestinationSlot := ⟨.inr (t,⟨site,siteFit⟩),⟨pos-site*d.block,lane⟩⟩
  have back : site*d.block+(pos-site*d.block) = pos := by omega
  refine ⟨x,?_,fun pp lp => ⟨rfl,?_⟩⟩
  · let raw := site*d.block+(pos-site*d.block)
    let proc := raw/d.stride
    let field := (raw%d.stride)/spacing
    let start' := proc*d.stride+field*spacing
    let step := site-start'/d.block
    have hp : proc = p.val := by simp only [proc,raw,back,pIdx]
    have hf : field = f.val := by simp only [field,raw,back,fIdx]
    have hstart : start' = start := by simp only [start',hp,hf,start]
    have hs : step = k.val := by simp only [step,hstart,site,Nat.add_sub_cancel_left]
    change (d.liveIndex t proc field step,raw-(slice start' d.literal d.block step).1) = _
    rw [hp,hf,hstart,hs,show raw = pos from back]
    change (_,pos-sl.1) = _
    simp only [pos,Nat.add_sub_cancel_left]
  · change (lp (t.val*d.sites+site)).2+(sl.1-site*d.block)+e = (lp (t.val*d.sites+site)).2+(pos-site*d.block)
    have lb : site*d.block ≤ sl.1 := le_max_right ..
    dsimp only [pos]; omega

private theorem width_eq (d : Layout) (pp lp : ℕ → ℕ × ℕ) (i : ℕ) :
    (d.row pp lp i).width = (d.row (fun _ => (0,0)) (fun _ => (0,0)) i).width := by
  unfold Layout.row
  split <;> rfl

private theorem slot_exists (d : Layout) (bounds : d.DestinationBounds) (i : Fin d.candidates) (e : ℕ)
    (he : e < (d.row (fun _ => (0,0)) (fun _ => (0,0)) i).width) :
    ∃ x : d.DestinationSlot, d.recoverDestination x = (i.val,e) ∧ ∀ pp lp,
      (d.row pp lp i).cell = (d.keyPlacement pp lp x.1).1 ∧
      (d.row pp lp i).slot+e = (d.keyPlacement pp lp x.1).2+x.2.val := by
  by_cases privateRow : i.val < 2*d.entries
  · let j : Fin d.entries := ⟨i.val/2, (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)⟩
    let k : Fin 2 := ⟨i.val%2, Nat.mod_lt _ (by decide)⟩
    have eq : privateIndex j k = i.val := Nat.div_add_mod i.val 2
    rw [← eq,(d.row_privateIndex _ _ j k).2] at he
    obtain ⟨x,hx,hh⟩ := private_slot d bounds j k e he
    refine ⟨x,hx.trans (congrArg (·,e) eq),fun pp lp => ?_⟩
    rw [← eq,(d.row_privateIndex pp lp j k).2]
    exact hh pp lp
  · let n := i.val-2*d.entries
    let pieces := d.literal/d.block+2
    let u := n/pieces
    let a := u/d.fields
    have hn : n < d.teams*d.processors*d.fields*pieces := by
      have hi := i.isLt
      change i.val < 2*d.entries + d.teams*d.processors*d.fields*pieces at hi
      dsimp only [n]; omega
    have hp : 0 < pieces := Nat.zero_lt_succ _
    have hf : 0 < d.fields := by
      by_contra! hz
      rw [show d.fields = 0 from by omega, Nat.mul_zero, Nat.zero_mul] at hn
      omega
    have hu : u < d.teams*d.processors*d.fields := (Nat.div_lt_iff_lt_mul hp).mpr hn
    have ha : a < d.teams*d.processors := (Nat.div_lt_iff_lt_mul hf).mpr hu
    let t : Fin d.teams := ⟨a/d.processors,(Nat.div_lt_iff_lt_mul bounds.processors).mpr ha⟩
    let p : Fin d.processors := ⟨a%d.processors,Nat.mod_lt _ bounds.processors⟩
    let f : Fin d.fields := ⟨u%d.fields,Nat.mod_lt _ hf⟩
    let k : Fin pieces := ⟨n%pieces,Nat.mod_lt _ hp⟩
    have eq : d.liveIndex t p f k = i.val := liveReencode d i (by omega)
    rw [← eq,(d.row_liveIndex _ _ t p f k).2] at he
    obtain ⟨x,hx,hh⟩ := live_slot d bounds t p f k e he
    refine ⟨x,hx.trans (congrArg (·,e) eq),fun pp lp => ?_⟩
    rw [← eq,(d.row_liveIndex pp lp t p f k).2]
    exact hh pp lp

/-- Classify a genuine candidate bit by its logical word and lane. The defining choice
uses the raw candidate index and bit, and the witness works for every placement. -/
noncomputable def Layout.destinationKey (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (b : d.CandidateBit pp lp) : d.DestinationSlot :=
  Classical.choose (slot_exists d bounds b.1 b.2.val ((width_eq d pp lp b.1) ▸ b.2.isLt))

/-- The key and lane recover the original candidate number and the bit within it. -/
theorem Layout.recover_destinationKey (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (b : d.CandidateBit pp lp) :
    d.recoverDestination (d.destinationKey pp lp bounds b) = (b.1.val,b.2.val) :=
  (Classical.choose_spec (slot_exists d bounds b.1 b.2.val ((width_eq d pp lp b.1) ▸ b.2.isLt))).1

/-- Distinct populated candidate bits occupy distinct logical word/lane pairs. -/
theorem Layout.destinationKey_injective (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds) :
    Function.Injective (d.destinationKey pp lp bounds) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ eq
  have back := (d.recover_destinationKey pp lp bounds ⟨i,e⟩).symm.trans
    ((congrArg d.recoverDestination eq).trans (d.recover_destinationKey pp lp bounds ⟨j,f⟩))
  have ij : i = j := Fin.ext (congrArg Prod.fst back)
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext (congrArg Prod.snd back))

/-- The row actually names the cell in the placement directory, and its receiving slot
plus the bit offset is the placed word base plus the logical lane. -/
theorem Layout.destinationKey_placement (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (b : d.CandidateBit pp lp) :
    let x := d.destinationKey pp lp bounds b
    (d.row pp lp b.1).cell = (d.keyPlacement pp lp x.1).1 ∧
      (d.row pp lp b.1).slot+b.2.val = (d.keyPlacement pp lp x.1).2+x.2.val :=
  (Classical.choose_spec (slot_exists d bounds b.1 b.2.val ((width_eq d pp lp b.1) ▸ b.2.isLt))).2 pp lp

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataAddresses
section
/-! # Absolute cell-bank addresses of the true compacted demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open Function

/-- An actual bit of the compacted output of the public placement scan. -/
abbrev Layout.PopulatedBit (d : Layout) (pp lp : ℕ → ℕ × ℕ) :=
  (i : Fin (d.directory pp lp).length) × Fin ((d.directory pp lp)[i.val]).width

/-- Forget only the compression of empty rows. The bit number within the row
is retained unchanged. -/
def Layout.rawBit (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (b : d.PopulatedBit pp lp) : d.CandidateBit pp lp :=
  ⟨d.populatedIndex pp lp b.1, ⟨b.2.val, by simpa only [← d.populatedRow pp lp] using b.2.isLt⟩⟩

private theorem rawBit_injective (d : Layout) (pp lp : ℕ → ℕ × ℕ) :
    Injective (d.rawBit pp lp) := by
  rintro ⟨i,k⟩ ⟨i',k'⟩ e
  obtain rfl : i = i' := (d.populatedIndex pp lp).injective (congrArg Sigma.fst e)
  exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x : d.CandidateBit pp lp => x.2.val) e))

/-- Absolute destination of one packed demand lane in fixed-stride cell banks. -/
def Layout.deliveredAt (d : Layout) (pp lp : ℕ → ℕ × ℕ) (origin stride : ℕ)
    (b : d.PopulatedBit pp lp) : ℕ :=
  let r := (d.directory pp lp)[b.1.val]
  origin+r.cell*stride+r.slot+b.2.val

/-- The frame's private and live placement entries refer to distinct logical words
of the full supplied-input bank. Its prefix offsets may include other supplied words
that do not occur in this delivery directory. -/
structure BankPlacement (d : Layout) (pp lp : ℕ → ℕ × ℕ) (A : Type*) [Fintype A]
    {cells : ℕ} (cell : A → Fin cells) (id : A ↪ ℕ) (width : A → ℕ) where
  /-- Public supplied-word index corresponding to each private description or live-site word. -/
  key : d.DestinationKey ↪ A
  /-- The true number of private or live slots at each supplied word. -/
  width_eq : ∀ k, width (key k) = d.keyWidth k
  /-- The addressed physical placement table gives its actual owner and prefix displacement. -/
  entry : ∀ k, d.keyPlacement pp lp k =
    ((cell (key k)).val, DataSlabs.base cell id width (key k))

namespace BankPlacement

variable {d : Layout} {pp lp : ℕ → ℕ × ℕ} {A : Type*} [Fintype A] {cells : ℕ}
    {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width)

/-- Send the logical word and lane to its actual typed bank index. -/
def slot (x : d.DestinationSlot) : (a : A) × Fin (width a) :=
  ⟨place.key x.1, x.2.cast (place.width_eq x.1).symm⟩

private theorem slot_injective : Injective place.slot := by
  rintro ⟨a,k⟩ ⟨b,j⟩ e
  obtain rfl : a = b := place.key.injective (congrArg Sigma.fst e)
  exact congrArg (Sigma.mk a) (Fin.ext (congrArg (fun x : (a : A) × Fin (width a) => x.2.val) e))

/-- The lowered absolute destination equals the injective typed slab address of the
private or live bit recovered from the true source candidate. -/
theorem deliveredAt_eq (bound : d.DestinationBounds) (origin stride : ℕ) (b : d.PopulatedBit pp lp) :
    d.deliveredAt pp lp origin stride b = DataSlabs.address cell id width origin stride
      (place.slot (d.destinationKey pp lp bound (d.rawBit pp lp b))) := by
  let x := d.rawBit pp lp b
  let y := d.destinationKey pp lp bound x
  have row := d.populatedRow pp lp b.1
  obtain ⟨hc,hl⟩ := d.destinationKey_placement pp lp bound x
  change (d.row pp lp x.1).cell = (d.keyPlacement pp lp y.1).1 at hc
  change (d.row pp lp x.1).slot+b.2.val = (d.keyPlacement pp lp y.1).2+y.2.val at hl
  rw [place.entry] at hc hl
  change origin+((d.directory pp lp)[b.1.val]).cell*stride+((d.directory pp lp)[b.1.val]).slot+b.2.val =
    origin+(cell (place.key y.1)).val*stride+DataSlabs.base cell id width (place.key y.1)+y.2.val
  rw [congrArg Row.cell row, congrArg Row.slot row]
  change origin+(d.row pp lp x.1).cell*stride+(d.row pp lp x.1).slot+b.2.val = _
  rw [hc, Nat.add_assoc, hl, ← Nat.add_assoc]

include place

/-- Distinct populated data slots never overwrite each other, including demands split
at a processor or site boundary. -/
theorem deliveredAt_injective (bound : d.DestinationBounds) (origin stride : ℕ)
    (room : ∀ c, DataSlabs.size cell width c ≤ stride) : Injective (d.deliveredAt pp lp origin stride) := by
  intro x y eq
  rw [place.deliveredAt_eq bound, place.deliveredAt_eq bound] at eq
  exact rawBit_injective d pp lp ((d.destinationKey_injective pp lp bound)
    (place.slot_injective (DataSlabs.address_injective cell id width origin stride room eq)))

/-- Every actual delivery lane lies below the end of the complete allocated data bank. -/
theorem deliveredAt_lt (bound : d.DestinationBounds) (origin stride : ℕ)
    (room : ∀ c, DataSlabs.size cell width c ≤ stride) (x : d.PopulatedBit pp lp) :
    d.deliveredAt pp lp origin stride x < origin+cells*stride := by
  rw [place.deliveredAt_eq bound]
  generalize place.slot (d.destinationKey pp lp bound (d.rawBit pp lp x)) = y
  obtain ⟨a,i⟩ := y
  have h := (Nat.add_lt_add_left i.isLt (DataSlabs.base cell id width a)).trans_le
    ((DataSlabs.base_end_le cell id width a).trans (room _))
  have ht := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt (cell a).isLt)
  rw [Nat.succ_mul] at ht
  change origin + (cell a).val * stride + DataSlabs.base cell id width a + i.val < _
  omega

end BankPlacement
end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataPlacement
section
/-! # Concrete two-word private and live placement tables for cell data slots -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open Function

/-- At a private-site index the table stores its owner and the start of that description's
input word. All out-of-range lookups take the same unused value. -/
def Layout.privatePlacements (d : Layout) (place : d.DestinationKey → ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  if h : i < d.entries then place (.inl ⟨i,h⟩) else (0,0)

/-- At flat team/site index the table stores the owner and the start of the block
receiving this site's genuine live argument fields. -/
def Layout.livePlacements (d : Layout) (place : d.DestinationKey → ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  if h : i < d.teams*d.sites then place (.inr (finProdFinEquiv.symm ⟨i,h⟩)) else (0,0)

/-- The two physical lookup domains partition the typed word keys, even when a team
has zero sites or when there are no private descriptions. -/
theorem Layout.keyPlacement_tabulate (d : Layout) (place : d.DestinationKey → ℕ × ℕ)
    (k : d.DestinationKey) :
    d.keyPlacement (d.privatePlacements place) (d.livePlacements place) k = place k := by
  cases k with
  | inl j => simp [Layout.keyPlacement,Layout.privatePlacements]
  | inr ts =>
    obtain ⟨t,s⟩ := ts
    have index : (finProdFinEquiv (t,s)).val = t.val*d.sites+s.val := by
      simp only [finProdFinEquiv_apply_val, Nat.mul_comm d.sites t.val, Nat.add_comm]
    have fit : t.val*d.sites+s.val < d.teams*d.sites := index ▸ (finProdFinEquiv (t,s)).isLt
    change d.livePlacements place (t.val*d.sites+s.val) = place (.inr (t,s))
    simp only [Layout.livePlacements,dite_eq_left fit]
    rw [show (⟨t.val*d.sites+s.val,fit⟩ : Fin (d.teams*d.sites)) = finProdFinEquiv (t,s) from Fin.ext index.symm,
      Equiv.symm_apply_apply]

/-- Place both kinds of input in one compact bank per cell. The injection into the
full word directory may reserve distinct sections for private metadata and actual
algebraic input ports. There is no requirement that metadata be a tensor argument. -/
noncomputable def BankPlacement.tabulate (d : Layout) {A : Type*} [Fintype A] {cells : ℕ}
    (cell : A → Fin cells) (id : A ↪ ℕ) (width : A → ℕ) (key : d.DestinationKey ↪ A)
    (wordWidths : ∀ k, width (key k) = d.keyWidth k) :
    let place := fun k => ((cell (key k)).val, DataSlabs.base cell id width (key k))
    BankPlacement d (d.privatePlacements place) (d.livePlacements place) A cell id width :=
  ⟨key,wordWidths,fun k => d.keyPlacement_tabulate _ k⟩

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryCircuitCost
section
/-! # Gate and count-field budgets of the full public history tree

Proposition 7.2 traverses the selected history bottom up. Each of its `T` epochs
contains `b` shortening subrounds of fan-in `k`, so one output visits
`(k^b)^T` bottom bundles. The following counts allow different costs at the
bottom bundles and at the internal nodes. They apply to gate counts and to
public count fields, which are reserved once per internal node.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Filter TeamScales

/-- Cost of a full ordered history tree with the specified costs at leaves and internal nodes. -/
def historyTreeCost (k leaf node : ℕ) : ℕ → ℕ
  | 0 => leaf
  | d + 1 => k * historyTreeCost k leaf node d + node

/-- An upper bound on the local compilation recurrence bounds the whole tree,
including depth zero and a unary tree. -/
theorem le_historyTreeCost {k leaf node : ℕ} (cost : ℕ → ℕ) (d : ℕ)
    (base : cost 0 ≤ leaf) (step : ∀ j < d, cost (j+1) ≤ k * cost j + node) :
    cost d ≤ historyTreeCost k leaf node d := by
  induction d with
  | zero => exact base
  | succ d ih =>
    exact (step d (Nat.lt_succ_self d)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left k (ih (fun j hj => step j (by omega)))) node)

/-- There are `k^d` leaves and at most `d*k^d` internal nodes, including the root. -/
theorem historyTreeCost_le {k : ℕ} (hk : 0 < k) (leaf node d : ℕ) :
    historyTreeCost k leaf node d ≤ k^d * (leaf + d*node) := by
  induction d with
  | zero => simp [historyTreeCost]
  | succ d ih =>
    calc
      _ ≤ k * (k^d * (leaf + d*node)) + node :=
        Nat.add_le_add_right (Nat.mul_le_mul_left k ih) node
      _ ≤ k * (k^d * (leaf + d*node)) + k^(d+1)*node :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_left node (pow_pos hk _)) _
      _ = _ := by rw [pow_succ]; ring

/-- Traversal of all subrounds uses exactly the epoch pack multiplicity in the leaf factor. -/
theorem historyTreeCost_epochs {k : ℕ} (hk : 0 < k) (b t leaf node : ℕ) :
    historyTreeCost k leaf node (b*t) ≤ (k^b)^t * (leaf + (b*t)*node) := by
  rw [← pow_mul]
  exact historyTreeCost_le hk leaf node (b*t)

/-- The count bits of one public profile are indexed by seed, term, and word position.
There are no count fields at the leaves. -/
theorem historyProfileBits_le {k : ℕ} (hk : 0 < k) (b t seeds terms word : ℕ) :
    historyTreeCost k 0 (Fintype.card (Fin seeds × Fin terms × Fin word)) (b*t) ≤
      (k^b)^t * (b*t) * (seeds*terms*word) := by
  simpa [mul_assoc] using historyTreeCost_epochs hk b t 0 (seeds*terms*word)

/-- The strict Section 7.3 budget for a complete public traversal. The assumptions
on `leaf` and `node` are the sparse per-pack costs: tile count times maximum
descriptor count times a fixed power of the address width. The threshold is
independent of `r` and of the costs within those caps. -/
theorem eventually_historyTreeCost_below {α τ growth : ℝ} {k : ℕ} (b D : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) (γ : ℝ)
    (hγ : 2*α + 9/10 + 1/100 + τ/2000 < γ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r * (n : ℝ)^(9/10 : ℝ)) * (growth^T * width n α) * (logWidth r n : ℝ)^D
      ∀ leaf node : ℕ, (leaf : ℝ) ≤ cap → (node : ℝ) ≤ cap →
        (historyTreeCost k leaf node (b*T) : ℝ) < r * (n : ℝ)^γ := by
  have hK : 1 ≤ k^b := pow_pos hk b
  obtain ⟨ω,hω,work⟩ := eventually_sparse_resources_below hα hτ hτ' hK hteams hg hgrowth D γ hγ
  refine ⟨ω,hω,fun A hA => ?_⟩
  have hT : ∀ᶠ n : ℕ in atTop, 1 ≤ epochs τ n :=
    (VPVNP.Compression.tendsto_blockCount hτ).eventually_ge_atTop 1
  filter_upwards [hT, eventually_ge_atTop 1, work 1 (by norm_num),
    work (((b:ℝ)+1)*A) (by positivity)] with n hTn hn hrow hcost
  intro r hr hmax T cap leaf node hleaf hnode
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ht' : 1 ≤ (T : ℝ) := by exact_mod_cast hTn
  have hα' : 0 ≤ α := by linarith
  have hwidth : 1 ≤ width n α := Nat.le_floor (by simpa using Real.one_le_rpow hn' hα')
  have hteam : (k^b)^T ≤ teams α τ (k^b) n := Nat.le_mul_of_pos_left _ hwidth
  have htile : growth^T * (width n α : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) :=
    (by simpa only [one_mul] using (hrow r hr hmax).2.1 :
      growth^T * (width n α : ℝ) ≤ width n (1/100)).trans
        (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
  have ht := (hcost r hr hmax).2.2
  have hsum : (leaf : ℝ) + b*T*node ≤ (((b : ℝ)+1)*T)*cap := by
    calc
      _ ≤ cap + (b:ℝ)*T*cap := add_le_add hleaf (mul_le_mul_of_nonneg_left hnode (by positivity))
      _ ≤ T*cap + (b:ℝ)*T*cap := add_le_add_left
        (le_mul_of_one_le_left (hleaf.trans' (Nat.cast_nonneg leaf)) ht') _
      _ = _ := by ring
  have htree := historyTreeCost_epochs hk b T leaf node
  have htree' : (historyTreeCost k leaf node (b*T) : ℝ) ≤ ((k^b)^T : ℕ) *
      ((leaf : ℝ) + (b:ℝ)*T*node) := by exact_mod_cast htree
  calc
    _ ≤ _ := htree'
    _ ≤ (teams α τ (k^b) n : ℝ) * ((((b:ℝ)+1)*T)*cap) :=
      mul_le_mul (by exact_mod_cast hteam) hsum (by positivity) (by positivity)
    _ ≤ (teams α τ (k^b) n : ℝ) * ((((b:ℝ)+1)*T) *
          (A * (r * (n : ℝ)^(9/10 : ℝ)) * (n : ℝ)^(1/100 : ℝ) * (logWidth r n : ℝ)^D)) := by
      dsimp only [cap]
      gcongr
    _ = _ := by ring
    _ < _ := ht

/-- The manuscript's strict exponent for reconstructing all public histories. -/
theorem eventually_historyTreeCost {α τ growth : ℝ} {k : ℕ} (b D : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r * (n : ℝ)^(9/10 : ℝ)) * (growth^T * width n α) * (logWidth r n : ℝ)^D
      ∀ leaf node : ℕ, (leaf : ℝ) ≤ cap → (node : ℝ) ≤ cap →
        (historyTreeCost k leaf node (b*T) : ℝ) < r * (n : ℝ)^(93/100 : ℝ) :=
  eventually_historyTreeCost_below b D hα hτ hτ' hk hteams hg hgrowth (93/100) (by linarith)

end Packing

end BorderVNP
end Computability
end OAI
end
