-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0336
import OAI.Fused.B0308x1
import OAI.Fused.B0323x1
import OAI.Fused.B0280x0
import OAI.Fused.B0296
import OAI.Fused.B0322x2
import OAI.Fused.B0208
import OAI.Fused.B0221

-- SOURCE OAI.Computability.BorderVNP.CubeScatterGlobalCrossKeys
section
/-! # Reassembling every strict row into one global shared-cut assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned VPVNP.MotifBase

variable {n d blocks h K : ℕ}

/-- The active bits crossing one grouping cut: selected-axis supply lanes
and singleton slots with different endpoint symbols on this axis. -/
abbrev GlobalCrossBit (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) :=
  (Σ p : Packet n d blocks, CrossLane (select p) i s) ⊕
    {z : SingleSlot n d blocks (h*b) // z.1.val.1 i ≠ z.1.val.2 i}

private def sortedSymbols (a b : Fin d) (ne : a ≠ b) : Symbols d :=
  if lt : a < b then ⟨(a,b),lt⟩ else ⟨(b,a),lt_of_le_of_ne (le_of_not_gt lt) ne.symm⟩

private theorem sortedSymbols_row (a b : Fin d) (ne : a ≠ b) :
    Sym2.mk a b = Sym2.mk (sortedSymbols a b ne).val.1 (sortedSymbols a b ne).val.2 := by
  unfold sortedSymbols
  split <;> first | rfl | exact Sym2.eq_swap

private theorem symbols_inj {x y : Symbols d} (h : Sym2.mk x.val.1 x.val.2 = Sym2.mk y.val.1 y.val.2) : x = y := by
  rcases Sym2.eq_iff.mp h with h | ⟨h₁,h₂⟩
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · have lt := x.property
    rw [h₁,h₂] at lt
    exact (y.property.not_gt lt).elim

private theorem singleton_ne {b : ℕ} {i : Fin (n+1)} {sym : Symbols d} {z : SingleSlot n d blocks (h*b)}
    (row : itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk sym.val.1 sym.val.2) : z.1.val.1 i ≠ z.1.val.2 i := by
  intro eq
  have hr : (itemRow i (.inr z : Item n d blocks (h*b))).IsDiag := Sym2.mk_isDiag_iff.mpr eq
  exact sym.property.ne (Sym2.mk_isDiag_iff.mp (row ▸ hr))

/-- Forget the row tag while retaining the complete physical bit identity. -/
def globalOfRow {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d} :
    RowCrossBit b s select i sym → GlobalCrossBit b s select i
  | .inl ⟨p,k⟩ => .inl ⟨p.val,k⟩
  | .inr z => .inr ⟨z.val,singleton_ne z.property⟩

private theorem same_single_row {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    {x y : Symbols d} (eq : x = y) (z : SingleSlot n d blocks (h*b))
    (hx : itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk x.val.1 x.val.2)
    (hy : itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk y.val.1 y.val.2) :
    (⟨x,.inr ⟨z,hx⟩⟩ : Σ t, RowCrossBit b s select i t) = ⟨y,.inr ⟨z,hy⟩⟩ := by
  subst y; rfl

/-- A shared singleton chooses the increasing representative of its two symbols;
a cut supply uses the increasing symbol pair of its physical packet. -/
def globalCrossBitEquiv (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) :
    (Σ sym : Symbols d, RowCrossBit b s select i sym) ≃ GlobalCrossBit b s select i where
  toFun x := globalOfRow x.2
  invFun
    | .inl ⟨p,k⟩ => ⟨p.1.1 i,.inl ⟨⟨p,rfl⟩,k⟩⟩
    | .inr ⟨z,ne⟩ => ⟨sortedSymbols _ _ ne,.inr ⟨z,sortedSymbols_row _ _ ne⟩⟩
  left_inv := by
    rintro ⟨sym,⟨⟨p,hp⟩,k⟩ | ⟨z,hz⟩⟩
    · subst sym; rfl
    · let ne := singleton_ne hz
      have he : sortedSymbols _ _ ne = sym := symbols_inj ((sortedSymbols_row _ _ ne).symm.trans hz)
      exact same_single_row he z _ _
  right_inv := by rintro (⟨p,k⟩|⟨z,hz⟩) <;> rfl

/-- Product of the actual raw suffix types over all strict symbol rows. -/
abbrev StrictCrossWords (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) :=
  (sym : Symbols d) → {xs : List Bool // xs.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i}

/-- A single assignment on the physical shared cut is equivalent to arbitrary
raw suffix words of the declared lengths on all strict rows simultaneously. -/
noncomputable def globalCrossEquiv (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) :
    (GlobalCrossBit b s select i → Bool) ≃ StrictCrossWords b s select i :=
  ((globalCrossBitEquiv b s select i).symm.arrowCongr (Equiv.refl Bool)).trans <|
    (Equiv.piCurry (fun (_ : Symbols d) _ => Bool)).trans (Equiv.piCongrRight (rowCrossEquiv b s select i))

/-- Each component of the global equivalence emits the native row keys in order. -/
theorem globalCrossEquiv_apply (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
    (f : GlobalCrossBit b s select i → Bool) (sym : Symbols d) :
    ((globalCrossEquiv b s select i) f sym).val = (rowCrossKeys b s select i sym).map (fun k => f (globalOfRow k)) := rfl

/-- Native payload identity of an active cut bit. -/
def globalBitIndex {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} :
    GlobalCrossBit b s select i → Assignment.BitIndex b s select
  | .inl ⟨p,k⟩ => .inr (.inr ⟨p,(k.1,i),k.2⟩)
  | .inr z => .inl z.val

private theorem globalBitIndex_injective {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} :
    Function.Injective (globalBitIndex (b := b) (s := s) (select := select) (i := i)) := by
  rintro (⟨p,v,j⟩|⟨z,ne⟩) (⟨p',v',j'⟩|⟨z',ne'⟩) he <;> cases he <;> rfl

/-- The region chosen by the paper's physical routing for every shared row key. -/
theorem route_rowBit {Team : Type*} {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    {sym : Symbols d} (owner : Fin d → Team) (x : RowCrossBit b s select i sym) :
    Assignment.route i owner (globalBitIndex (globalOfRow x)) = .inl (Sym2.mk sym.val.1 sym.val.2) := by
  rcases x with ⟨p,k⟩ | z
  · simp only [globalOfRow,globalBitIndex,Assignment.route,ite_true]
    exact congrArg Sum.inl ((packet_itemRow_eq_iff (width := h*b) i sym p.val).mpr p.property)
  · simp only [globalOfRow,globalBitIndex,Assignment.route,ite_eq_right (singleton_ne z.property)]
    exact congrArg Sum.inl z.property

private theorem global_of_shared {Team : Type*} {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    {owner : Fin d → Team} {r : Sym2 (Fin d)} (k : Assignment.BitIndex b s select) (hr : Assignment.route i owner k = .inl r) :
    ∃ x : GlobalCrossBit b s select i, globalBitIndex x = k := by
  rcases k with z | (a | ⟨p,⟨v,j⟩,a⟩)
  · by_cases eq : z.1.val.1 i = z.1.val.2 i
    · simp [Assignment.route,eq] at hr
    · exact ⟨.inr ⟨z,eq⟩,rfl⟩
  · simp [Assignment.route] at hr
  · by_cases eq : j = i
    · subst j; exact ⟨.inl ⟨p,v,a⟩,rfl⟩
    · simp [Assignment.route,eq] at hr

/-- The key type of a strict raw row is exactly the corresponding shared fiber
of `Assignment.Choices`, including when both groups belong to one team. -/
noncomputable def rowChoiceEquiv {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) (sym : Symbols d) :
    RowCrossBit b s select i sym ≃ {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inl (Sym2.mk sym.val.1 sym.val.2)} := by
  refine Equiv.ofBijective (fun x => ⟨globalBitIndex (globalOfRow x),route_rowBit owner x⟩) ⟨?_,?_⟩
  · intro x y he
    have eq := globalBitIndex_injective (congrArg Subtype.val he)
    have eq' : (⟨sym,x⟩ : Σ t, RowCrossBit b s select i t) = ⟨sym,y⟩ := (globalCrossBitEquiv b s select i).injective eq
    cases eq'; rfl
  · rintro ⟨k,hk⟩
    obtain ⟨x,rfl⟩ := global_of_shared k hk
    obtain ⟨⟨row,key⟩,rfl⟩ := (globalCrossBitEquiv b s select i).surjective x
    have same : row = sym := symbols_inj (Sum.inl.inj ((route_rowBit owner key).symm.trans hk))
    subst row
    exact ⟨key,rfl⟩

/-- The unordered routing row of a shared bit, with its unique increasing representative. -/
def globalRow {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    (x : GlobalCrossBit b s select i) : Symbols d := ((globalCrossBitEquiv b s select i).symm x).1

/-- Every shared bit actually routes to its reconstructed row. -/
theorem route_global {Team : Type*} {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    (owner : Fin d → Team) (x : GlobalCrossBit b s select i) :
    Assignment.route i owner (globalBitIndex x) = .inl (Sym2.mk (globalRow x).val.1 (globalRow x).val.2) := by
  obtain ⟨⟨sym,k⟩,rfl⟩ := (globalCrossBitEquiv b s select i).surjective x
  simp only [globalRow,Equiv.symm_apply_apply]
  exact route_rowBit owner k

/-- The raw common-bit domain accounts for the entire shared half of the
existing physical assignment. Diagonal unordered rows have empty shared fibers. -/
noncomputable def globalSharedIndex {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) : GlobalCrossBit b s select i ≃
      (Σ r : Sym2 (Fin d), {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inl r}) := by
  let g (x : GlobalCrossBit b s select i) : Σ r : Sym2 (Fin d), {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inl r} :=
    ⟨Sym2.mk (globalRow x).val.1 (globalRow x).val.2,globalBitIndex x,route_global owner x⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro x y hxy
    exact globalBitIndex_injective (congrArg (fun q => q.2.val) hxy)
  · rintro ⟨r,k,hr⟩
    obtain ⟨x,rfl⟩ := global_of_shared k hr
    have same : r = Sym2.mk (globalRow x).val.1 (globalRow x).val.2 := Sum.inl.inj (hr.symm.trans (route_global owner x))
    subst r
    exact ⟨x,rfl⟩

/-- The private half of the physical choices, retaining the actual owning team. -/
abbrev PrivateBitChoices {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) :=
  (t : Team) → {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inr t} → Bool

/-- Physical distributed choices are exactly the raw suffixes for every strict
row and the original private team bits. This includes same-owner strict rows. -/
noncomputable def choiceWordsEquiv {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) : Assignment.Choices b s select i owner ≃
      StrictCrossWords b s select i × PrivateBitChoices b s select i owner := by
  let Shared := (r : Sym2 (Fin d)) → {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inl r} → Bool
  let split : Assignment.Choices b s select i owner ≃ Shared × PrivateBitChoices b s select i owner :=
    ⟨fun f => (fun r => f (.inl r),fun t => f (.inr t)),fun fg r => match r with
      | .inl r => fg.1 r | .inr t => fg.2 t,
      fun f => by funext r; cases r <;> rfl,fun _ => rfl⟩
  let shared : Shared ≃ (GlobalCrossBit b s select i → Bool) :=
    (Equiv.piCurry (fun (_ : Sym2 (Fin d)) _ => Bool)).symm.trans ((globalSharedIndex b s select i owner).symm.arrowCongr (Equiv.refl Bool))
  exact split.trans ((shared.trans (globalCrossEquiv b s select i)).prodCongr (Equiv.refl _))

private theorem lookup_at_region {Team : Type*} {b s : ℕ} {select : Packet n d blocks → Selector n K h}
    {i : Fin (n+1)} {owner : Fin d → Team} (f : Assignment.Choices b s select i owner) (k : Assignment.BitIndex b s select)
    {r : Assignment.Region d Team} (eq : Assignment.route i owner k = r) : f r ⟨k,eq⟩ = Assignment.lookup f k := by
  subst r; rfl

/-- The common suffix emitted by `choiceWordsEquiv` is exactly the physical
crossing stream formed by lookup in the existing distributed assignment. -/
theorem choiceWordsEquiv_shared {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) (f : Assignment.Choices b s select i owner) (sym : Symbols d) :
    (((choiceWordsEquiv b s select i owner) f).1 sym).val = commonCrossings b i sym select
      (fun p e j => Assignment.lookup f (.inr (.inr ⟨p,e,j⟩))) (fun z => Assignment.lookup f (.inl z)) := by
  rw [commonCrossings_eq_keys]
  apply List.map_congr_left
  intro x _
  let k := globalOfRow x
  change f (.inl (Sym2.mk (globalRow k).val.1 (globalRow k).val.2)) ⟨globalBitIndex k,route_global owner k⟩ = _
  rw [lookup_at_region f (globalBitIndex k) (route_global owner k)]
  cases x <;> rfl

/-- The team component of the equivalence is the original private routing fiber. -/
theorem choiceWordsEquiv_private {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) (f : Assignment.Choices b s select i owner) (t : Team) :
    ((choiceWordsEquiv b s select i owner) f).2 t = f (.inr t) := rfl

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamPrivateKeys
section
/-! # Bijection from physical private bits to the actual ordered team words

The team visits each directed symbol pair in ascending square-array order
and enters the local row program exactly when it owns the first symbol.
Two groups on the same team contribute their separate endpoint views.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical

variable {n d blocks h K : ℕ} {Team : Type*} [DecidableEq Team]
variable (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
variable (owner : Fin d → Team) (team : Team)

/-- Actual finite row block read by the selected team at the given square ordinal. -/
def teamBlock (q : Fin (d*d)) : List (Assignment.BitIndex b s select) :=
  let v := finProdFinEquiv.symm q
  if owner v.1 = team then rowPrivateKeys select i b s v else []

/-- Chronological private-key list of one team's outer symbol scan. -/
def teamPrivateKeys : List (Assignment.BitIndex b s select) :=
  (List.finRange (d*d)).flatMap (teamBlock b s select i owner team)

private theorem teamBlock_mem (q : Fin (d*d)) (k : Assignment.BitIndex b s select) :
    k ∈ teamBlock b s select i owner team q ↔
      privateView i k = some (finProdFinEquiv.symm q) ∧ owner (finProdFinEquiv.symm q).1 = team := by
  simp [teamBlock,rowPrivateKeys_mem,and_comm]

/-- The team's list is exhaustive exactly on its physical private routing fiber. -/
theorem teamPrivateKeys_mem (k : Assignment.BitIndex b s select) :
    k ∈ teamPrivateKeys b s select i owner team ↔ Assignment.route i owner k = .inr team := by
  simp only [teamPrivateKeys,List.mem_flatMap,List.mem_finRange,true_and,teamBlock_mem,route_private_iff_view]
  constructor
  · rintro ⟨q,hq⟩; exact ⟨_,hq⟩
  · rintro ⟨v,hv⟩; exact ⟨finProdFinEquiv v,by simpa only [Equiv.symm_apply_apply] using hv⟩

/-- Distinct directed endpoint views have disjoint private keys, including
when the same physical team enters both endpoint programs. -/
theorem teamPrivateKeys_nodup : (teamPrivateKeys b s select i owner team).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun q _ => ?_,(List.nodup_finRange (d*d)).imp ?_⟩
  · dsimp only [teamBlock]
    split <;> first | exact rowPrivateKeys_nodup .. | exact List.nodup_nil
  · intro q r ne
    exact List.disjoint_left.mpr fun k hq hr => ne (finProdFinEquiv.symm.injective (Option.some.inj
      (((teamBlock_mem ..).mp hq).1.symm.trans ((teamBlock_mem ..).mp hr).1)))

/-- Fixed-length arbitrary private tapes at every physical team. Lengths are
those of the actual local loops after the packet selectors are fixed. -/
abbrev TeamPrivateWords :=
  (t : Team) → {xs : List Bool // xs.length = (teamPrivateKeys b s select i owner t).length}

private def fiberKeys := (teamPrivateKeys b s select i owner team).attachWith
  (fun k => Assignment.route i owner k = .inr team) (fun _ hk => (teamPrivateKeys_mem ..).mp hk)

/-- A fixed private team word has exactly one labeling of its entire routed
fiber. The inverse reads the chronological index of each physical bit. -/
noncomputable def teamPrivateEquiv :
    ({k : Assignment.BitIndex b s select // Assignment.route i owner k = .inr team} → Bool) ≃
      {xs : List Bool // xs.length = (teamPrivateKeys b s select i owner team).length} := by
  classical
  let ks := fiberKeys b s select i owner team
  have cover (x : {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inr team}) : x ∈ ks :=
    (List.mem_attachWith _ x).mpr ((teamPrivateKeys_mem ..).mpr x.property)
  have nd : ks.Nodup := List.Nodup.of_map Subtype.val
    (by simpa only [ks,fiberKeys,List.attachWith_map_subtype_val] using teamPrivateKeys_nodup b s select i owner team)
  let ord := List.Nodup.getEquivOfForallMemList ks nd cover
  have len : ks.length = (teamPrivateKeys b s select i owner team).length := List.length_attachWith ..
  refine ⟨fun f => ⟨ks.map f,by simp only [List.length_map,len]⟩,
    fun xs k => xs.val[(ord.symm k).val]'(by rw [xs.property,← len]; exact (ord.symm k).isLt),?_,?_⟩
  · intro f
    funext k
    simp only [List.getElem_map]
    exact congrArg f (ord.apply_symm_apply k)
  · intro xs
    apply Subtype.ext
    apply List.ext_getElem (by simpa only [List.length_map] using len.trans xs.property.symm)
    intro j hj _
    have hj' : j < ks.length := by simpa using hj
    have eq : ord.symm (ks[j]) = ⟨j,hj'⟩ := ord.symm_apply_apply ⟨j,hj'⟩
    simp [eq]

/-- One independent native team tape per private physical routing fiber. -/
noncomputable def privateWordsEquiv :
    PrivateBitChoices b s select i owner ≃ TeamPrivateWords b s select i owner :=
  Equiv.piCongrRight (fun t => teamPrivateEquiv b s select i owner t)

/-- Shared suffixes and actual private team words together represent every
physical choice, with a unique inverse even when strict rows are co-owned. -/
noncomputable def nativeWordsEquiv :
    Assignment.Choices b s select i owner ≃ StrictCrossWords b s select i × TeamPrivateWords b s select i owner :=
  (choiceWordsEquiv b s select i owner).trans ((Equiv.refl _).prodCongr (privateWordsEquiv b s select i owner))

/-- Reading the encoded team's private word amounts to looking up its ordered
list in the original distributed assignment. -/
theorem nativeWordsEquiv_private (f : Assignment.Choices b s select i owner) :
    (((nativeWordsEquiv b s select i owner) f).2 team).val =
      (teamPrivateKeys b s select i owner team).map (Assignment.lookup f) := by
  change (fiberKeys b s select i owner team).map (f (.inr team)) = _
  rw [← List.attachWith_map_subtype_val (fun k hk => (teamPrivateKeys_mem b s select i owner team k).mp hk),
    List.map_map]
  apply List.map_congr_left
  rintro ⟨k,hk⟩ _
  change f (.inr team) ⟨k,hk⟩ = Assignment.lookup f k
  have read (r : Assignment.Region d Team) (h : Assignment.route i owner k = r) :
      f r ⟨k,h⟩ = Assignment.lookup f k := by subst r; rfl
  exact read _ hk

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterSelectorPrefix
section
/-! # Unique recovery of the physical selectors from a complete common prefix

At any fixed advertised coordinate the accepted packet trials determine the
order of the fixed-width selector words. Each valid little-endian ordinal
chooses exactly one summand. A short prefix, a long prefix, or an unused
ordinal fails the decoding test.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Tally VPVNP.BurstRAM VPVNP.RAMSerialization

variable {n K h : ℕ}

/-- Decode one complete selector field by the same little-endian ordinal used by the native reader. -/
def decodeSelector (n K h : ℕ) (bs : List Bool) : Option (Selector n K h) :=
  if hl : bs.length = selectorWidth n K h then
    let a := (VPVNP.RAMSerialization.wordBits (selectorWidth n K h)).symm (fun j => bs[j.val]'(by rw [hl]; exact j.isLt))
    if ha : a.val < Fintype.card (Selector n K h) then some ((selectorOrder n K h).symm ⟨a.val,ha⟩) else none
  else none

/-- Decoding a selected summand's physical prefix returns that summand. -/
theorem decodeSelector_encode (u : Selector n K h) : decodeSelector n K h (selectorStream u) = some u := by
  let a : Word (selectorWidth n K h) := ⟨(selectorOrder n K h u).val,
    (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩
  have eq : (VPVNP.RAMSerialization.wordBits _).symm (fun j : Fin (selectorWidth n K h) =>
      (selectorStream u)[j.val]'(by rw [selectorStream_length]; exact j.isLt)) = a := by
    apply (VPVNP.RAMSerialization.wordBits _).injective
    rw [Equiv.apply_symm_apply]
    funext j
    simp only [selectorStream,List.getElem_ofFn]
    rfl
  simp only [decodeSelector,dite_eq_left (selectorStream_length u),eq]
  have ha : a.val < Fintype.card (Selector n K h) := (selectorOrder n K h u).isLt
  rw [dite_eq_left ha]
  exact congrArg some ((selectorOrder n K h).symm_apply_apply u)

/-- A raw word decodes precisely when it is the unique correct physical selector encoding. -/
theorem decodeSelector_iff (bs : List Bool) (u : Selector n K h) :
    decodeSelector n K h bs = some u ↔ bs = selectorStream u := by
  constructor
  · unfold decodeSelector
    split
    · rename_i hl
      dsimp only
      split
      · rename_i ha
        intro hu
        obtain rfl := Option.some.inj hu
        apply List.ext_getElem (hl.trans (selectorStream_length _).symm)
        intro j hj _
        let k : Fin (selectorWidth n K h) := ⟨j,hl ▸ hj⟩
        have eq := congrFun ((VPVNP.RAMSerialization.wordBits (selectorWidth n K h)).apply_symm_apply
          (fun t => bs[t.val]'(by rw [hl]; exact t.isLt))) k
        simp only [selectorStream,List.getElem_ofFn,Equiv.apply_symm_apply]
        exact eq.symm
      · simp
    · simp
  · rintro rfl
    exact decodeSelector_encode _

/-- Decode the exact number of summands in the physical packet trial list. -/
def decodeSelectors (n K h : ℕ) : ℕ → List Bool → Option (List (Selector n K h))
  | 0,bs => if bs = [] then some [] else none
  | k+1,bs => do
      let u ← decodeSelector n K h (bs.take (selectorWidth n K h))
      let us ← decodeSelectors n K h k (bs.drop (selectorWidth n K h))
      return u::us

/-- A raw prefix is accepted exactly for the ordered list of actual selectors whose
native bit encodings concatenate to that prefix. This includes zero-width selector fields. -/
theorem decodeSelectors_iff (count : ℕ) (bs : List Bool) (us : List (Selector n K h)) :
    decodeSelectors n K h count bs = some us ↔ us.length = count ∧ bs = us.flatMap selectorStream := by
  induction count generalizing bs us with
  | zero =>
    cases bs <;> cases us <;> simp [decodeSelectors]
  | succ k ih =>
    simp only [decodeSelectors,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,decodeSelector_iff,ih]
    constructor
    · rintro ⟨u,head,tail,⟨len,rest⟩,rfl⟩
      exact ⟨by simp [len],by rw [List.flatMap_cons,← head,← rest,List.take_append_drop]⟩
    · cases us with
      | nil => simp
      | cons u us =>
        rintro ⟨len,rfl⟩
        refine ⟨u,?_,us,⟨by simpa using len,?_⟩,rfl⟩
        · rw [List.flatMap_cons,← selectorStream_length u,List.take_append_length]
        · rw [List.flatMap_cons,← selectorStream_length u,List.drop_append_length]

/-- Native fixed-width decoding of a valid symbol-pair prefix visits exactly the
summands at the true physical packets in their increasing trial order. -/
theorem commonSelectors_decode {d blocks : ℕ} (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (sym : Symbols d) :
    decodeSelectors n K h (packetVisits blocks i sym).length (commonSelectors select i sym) =
      some ((packetVisits blocks i sym).map select) := by
  apply (decodeSelectors_iff ..).mpr
  exact ⟨List.length_map _,by simp [commonSelectors,List.flatMap_map,Function.comp_def]⟩

/-- At a fixed grouping coordinate, equality of all shared selector prefixes
forces equality of the complete selector tuple, including packets on different rows. -/
theorem commonSelectors_injective {d blocks : ℕ} (i : Fin (n+1))
    {u v : Packet n d blocks → Selector n K h}
    (eq : ∀ sym : Symbols d, commonSelectors u i sym = commonSelectors v i sym) : u = v := by
  funext p
  let sym := p.1.1 i
  have decoded := (commonSelectors_decode u i sym).symm.trans
    ((congrArg (decodeSelectors n K h (packetVisits blocks i sym).length) (eq sym)).trans
      (commonSelectors_decode v i sym))
  exact List.map_inj_left.mp (Option.some.inj decoded) p ((mem_packetVisits ..).mpr rfl)

/-- For an advertised grouping coordinate, the collection of all raw shared selector
prefixes passes exactly when one complete tuple of physical selectors realizes them.
The grouping coordinate is fixed before this test, so its later minimality check can
use the reconstructed summands. -/
theorem validPrefixes_iff_existsUnique {d blocks : ℕ} (i : Fin (n+1)) (raw : Symbols d → List Bool) :
    (∀ sym, (decodeSelectors n K h (packetVisits blocks i sym).length (raw sym)).isSome) ↔
      ∃! u : Packet n d blocks → Selector n K h, ∀ sym, raw sym = commonSelectors u i sym := by
  classical
  constructor
  · intro valid
    choose us read using fun sym => Option.isSome_iff_exists.mp (valid sym)
    have decode (sym : Symbols d) := (decodeSelectors_iff ..).mp (read sym)
    have index (sym : Symbols d) (p : Packet n d blocks) (hp : p.1.1 i = sym) :
        (packetVisits blocks i sym).idxOf p < (us sym).length := by
      rw [(decode sym).1]
      exact List.idxOf_lt_length_iff.mpr ((mem_packetVisits ..).mpr hp)
    let u (p : Packet n d blocks) := (us (p.1.1 i))[(packetVisits blocks i (p.1.1 i)).idxOf p]'(index _ _ rfl)
    have atIndex (sym : Symbols d) (p : Packet n d blocks) (hp : p.1.1 i = sym) :
        u p = (us sym)[(packetVisits blocks i sym).idxOf p]'(index sym p hp) := by subst sym; rfl
    have hu (sym : Symbols d) : (packetVisits blocks i sym).map u = us sym := by
      apply List.ext_getElem ((List.length_map _).trans (decode sym).1.symm)
      intro k hk _
      have kl : k < (packetVisits blocks i sym).length := by simpa using hk
      let p := (packetVisits blocks i sym)[k]
      have mem : p ∈ packetVisits blocks i sym := List.getElem_mem kl
      have ord : (packetVisits blocks i sym).idxOf p = k := (packetVisits_nodup ..).idxOf_getElem k kl
      simpa only [List.getElem_map,ord] using atIndex sym p ((mem_packetVisits ..).mp mem)
    have field (sym : Symbols d) : raw sym = commonSelectors u i sym := by
      exact (decode sym).2.trans (by rw [← hu sym]; simp [commonSelectors,List.flatMap_map,Function.comp_def])
    exact ⟨u,field,fun v hv => commonSelectors_injective i fun sym => (hv sym).symm.trans (field sym)⟩
  · rintro ⟨u,fields,_⟩ sym
    rw [fields sym,commonSelectors_decode]
    rfl

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterCommonDecoder
section
/-! # The complete shared lists of one advertised declaration

The selector prefix is decoded before the dependent crossing suffix. A passing
declaration fixes the grouping coordinate and the advertised lengths in all
rows. Each accepted collection of shared words corresponds to exactly one
complete selector tuple and one assignment to every shared cut bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical

variable {n d blocks b h K s : ℕ}

/-- Payload of a valid declaration before any group-private bits are read. -/
abbrev DeclaredShared (blocks b h K s : ℕ) (D : LengthDeclaration n d) :=
  (u : {u : Packet n d blocks → Selector n K h // passesLengths b s u D}) ×
    ((sym : Symbols d) → RowCrossBit b s u.val D.1 sym → Bool)

/-- Actual shared words in native execution order, one selector prefix and one cut suffix per strict row. -/
def sharedWords (D : LengthDeclaration n d) (a : DeclaredShared blocks b h K s D) (sym : Symbols d) : List Bool :=
  commonSelectors a.1.val D.1 sym ++ (rowCrossKeys b s a.1.val D.1 sym).map (a.2 sym)

/-- Format checks on the complete raw lists followed by the physical row and coordinate tests on decoded selectors. -/
structure AcceptsShared (blocks b h K s : ℕ) (D : LengthDeclaration n d) (raw : Symbols d → List Bool) : Prop where
  /-- The raw width is exactly that of the shared transmission row. -/
  lengths : ∀ sym, (raw sym).length = rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2) +
    D.2 (Sym2.mk sym.val.1 sym.val.2) D.1
  /-- Each of the native selector reads returns a valid in-range ordinal. -/
  selectors : ∀ sym, (decodeSelectors n K h (packetVisits blocks D.1 sym).length
    ((raw sym).take (rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)))).isSome
  /-- Once the selector prefixes fix the summands, their true widths and first minimum are checked. -/
  declaration : ∀ select : Packet n d blocks → Selector n K h,
    (∀ sym : Symbols d, (raw sym).take (rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)) =
      commonSelectors select D.1 sym) → passesLengths b s select D

private theorem sharedPrefix (D : LengthDeclaration n d) (a : DeclaredShared blocks b h K s D) (sym : Symbols d) :
    (sharedWords D a sym).take (rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)) =
      commonSelectors a.1.val D.1 sym := by
  rw [sharedWords,← commonSelectors_length a.1.val D.1 sym,List.take_append_length]

private theorem sharedSuffix (D : LengthDeclaration n d) (a : DeclaredShared blocks b h K s D) (sym : Symbols d) :
    (sharedWords D a sym).drop (rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)) =
      (rowCrossKeys b s a.1.val D.1 sym).map (a.2 sym) := by
  rw [sharedWords,← commonSelectors_length a.1.val D.1 sym,List.drop_append_length]

/-- Encoding a physical shared payload passes all actual shared-list and declaration tests. -/
theorem sharedWords_accept (D : LengthDeclaration n d) (a : DeclaredShared blocks b h K s D) :
    AcceptsShared blocks b h K s D (sharedWords D a) := by
  constructor
  · intro sym
    simp only [sharedWords,List.length_append,List.length_map,commonSelectors_length,rowCrossKeys_length,a.1.property.1]
  · intro sym
    rw [sharedPrefix,commonSelectors_decode]
    rfl
  · intro select prefixes
    have eq := commonSelectors_injective D.1 (fun sym => (prefixes sym).symm.trans (sharedPrefix D a sym))
    exact eq ▸ a.1.property

/-- Each accepted set of routed raw lists has one physical shared payload, with
its full selector tuple and its exact active cut-lane values. -/
theorem sharedWords_iff (D : LengthDeclaration n d) (raw : Symbols d → List Bool) :
    AcceptsShared blocks b h K s D raw ↔ ∃! a : DeclaredShared blocks b h K s D, sharedWords D a = raw := by
  constructor
  · intro accepted
    let width (sym : Symbols d) := rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)
    let prefixBits (sym : Symbols d) := (raw sym).take (width sym)
    obtain ⟨select,sel,unique⟩ := (validPrefixes_iff_existsUnique (blocks := blocks) (K := K) (h := h)
      D.1 prefixBits).mp accepted.selectors
    have passing := accepted.declaration select sel
    have slen (sym : Symbols d) :
        ((raw sym).drop (width sym)).length = subtotals itemRow (crossCount b s select) D.1
          (Sym2.mk sym.val.1 sym.val.2) D.1 := by
      rw [List.length_drop,accepted.lengths,← passing.1]
      exact Nat.add_sub_cancel_left ..
    let payload (sym : Symbols d) := (rowCrossEquiv b s select D.1 sym).symm
      ⟨(raw sym).drop (width sym),slen sym⟩
    let a : DeclaredShared blocks b h K s D := ⟨⟨select,passing⟩,payload⟩
    have emits : sharedWords D a = raw := by
      funext sym
      have suffix := congrArg Subtype.val ((rowCrossEquiv b s select D.1 sym).apply_symm_apply
        ⟨(raw sym).drop (width sym),slen sym⟩)
      change commonSelectors select D.1 sym ++ (rowCrossKeys b s select D.1 sym).map (payload sym) = _
      change (rowCrossKeys b s select D.1 sym).map (payload sym) = (raw sym).drop (width sym) at suffix
      rw [← sel sym,suffix]
      exact List.take_append_drop ..
    refine ⟨a,emits,?_⟩
    rintro ⟨⟨select',passing'⟩,pay'⟩ he
    let a' : DeclaredShared blocks b h K s D := ⟨⟨select',passing'⟩,pay'⟩
    have hsel := unique select' (fun sym => by
      change (raw sym).take (width sym) = _
      rw [← congrFun he sym]
      exact sharedPrefix D a' sym)
    subst select'
    have eq : pay' = payload := by
      funext sym
      apply (rowCrossEquiv b s select D.1 sym).injective
      apply Subtype.ext
      have hh := congrArg (List.drop (width sym)) (congrFun (he.trans emits.symm) sym)
      exact (sharedSuffix D _ sym).symm.trans (hh.trans (sharedSuffix D a sym))
    subst pay'
    rfl
  · rintro ⟨a,he,_⟩
    exact he ▸ sharedWords_accept D a

/-- Bijection used to replace the sum over passing physical shared words with the sum over the mathematical payloads. -/
noncomputable def declaredSharedEquiv (blocks b h K s : ℕ) (D : LengthDeclaration n d) :
    DeclaredShared blocks b h K s D ≃ {raw : Symbols d → List Bool // AcceptsShared blocks b h K s D raw} := by
  refine Equiv.ofBijective (fun a => ⟨sharedWords D a,sharedWords_accept D a⟩) ⟨?_,?_⟩
  · intro a a' he
    have ha := (sharedWords_iff D (sharedWords D a)).mp (sharedWords_accept D a)
    exact ha.unique rfl (congrArg Subtype.val he).symm
  · intro raw
    obtain ⟨a,he,_⟩ := (sharedWords_iff D raw.val).mp raw.property
    exact ⟨a,Subtype.ext he⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterRawPrefixChunks
section
/-! # Reconstructing the physical selector prefix from the native trial reads

A valid packet trial consumes one fixed-width chunk at the compact rank of
that trial. An invalid trial consumes zero bits. These chunks reconstruct
the entire received selector stream and its decoding, also for width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned RoutingISA.OwnedVertex Tally VPVNP.BurstRAM

variable {n d blocks w : ℕ}

/-- Bits read from the received list at a fixed start and width. -/
def rawChunk (raw : List Bool) (off width : ℕ) : List Bool := (raw.drop off).take width

/-- A completely represented chunk has the native read width. -/
theorem rawChunk_length (raw : List Bool) (off width : ℕ) (fits : off+width ≤ raw.length) :
    (rawChunk raw off width).length = width := by
  simp only [rawChunk,List.length_take,List.length_drop]
  omega

/-- The chunk is present at the physical shared-row base plus its exact offset. -/
theorem Resident.chunk {src : Set ℕ} {m : Memory w} {base : ℕ} {raw : List Bool}
    (res : Resident src m base raw) (off width : ℕ) (bound : off ≤ raw.length) :
    Resident src m (base+off) (rawChunk raw off width) := by
  let preBits := raw.take off
  let suffix := raw.drop off
  let endWords := suffix.drop width
  have split : preBits ++ rawChunk raw off width ++ endWords = raw := by
    simp only [preBits,rawChunk,endWords,suffix,List.append_assoc,List.take_append_drop]
  have slice := Resident.slice preBits (rawChunk raw off width) endWords (split ▸ res)
  simpa only [preBits,List.length_take,Nat.min_eq_left bound] using slice

/-- The exact compact selector interval of one native packet trial. -/
def selectorChunk (K h : ℕ) (raw : List Bool) (i : Fin (n+1)) (pair : Symbols d)
    (t : Fin (packetTrials n d blocks)) : List Bool :=
  rawChunk raw (selectedPrefix (blocks := blocks) i pair t.val * selectorWidth n K h) (selectorWidth n K h)

/-- Every valid trial's selector interval is in range in the received fixed-width row. -/
theorem selectorChunk_fits (K h : ℕ) (raw : List Bool) (i : Fin (n+1)) (pair : Symbols d)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (t : Fin (packetTrials n d blocks)) (ht : packetTrialValid t) :
    selectedPrefix (blocks := blocks) i pair t.val * selectorWidth n K h + selectorWidth n K h ≤ raw.length := by
  rw [len,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (selectedPrefix_capacity i pair t ht)

/-- The compact counter advances exactly on valid native trials. -/
theorem selectedPrefix_next (i : Fin (n+1)) (pair : Symbols d) (t : Fin (packetTrials n d blocks)) :
    selectedPrefix (blocks := blocks) i pair (t.val+1) = selectedPrefix (blocks := blocks) i pair t.val +
      (if packetTrialValid t then 1 else 0) := by
  unfold selectedPrefix
  rw [Finset.sum_range_succ]
  by_cases good : packetTrialValid t <;> simp [packetAtNat,packetTrial,t.isLt,good]

/-- The actual common prefix of a row is fixed by the chunks consumed at all
valid native trials. The accumulator skips invalid trials in their native order. -/
theorem raw_eq_commonSelectors_of_chunks {K h : ℕ} (u : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (pair : Symbols d) (raw : List Bool)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (chunks : ∀ (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t),
      selectorChunk K h raw i pair t = selectorStream (u (packetRowEquiv i pair ⟨t,ok⟩).val)) :
    raw = commonSelectors u i pair := by
  let emit (t : Fin (packetTrials n d blocks)) := (packetTrial i pair t).toList.flatMap (selectorStream ∘ u)
  let off (k : ℕ) := selectedPrefix (blocks := blocks) i pair k * selectorWidth n K h
  have pre (k : ℕ) (hk : k ≤ packetTrials n d blocks) : raw.take (off k) = trialPrefix emit k := by
    induction k with
    | zero => simp [off,selectedPrefix,trialPrefix]
    | succ k ih =>
      let t : Fin (packetTrials n d blocks) := ⟨k,hk⟩
      rw [show k+1 = t.val+1 from rfl,trialPrefix_step emit t]
      by_cases ok : packetTrialValid t
      · have inc : off (t.val+1) = off t.val + selectorWidth n K h := by
          simp only [off,selectedPrefix_next,ite_eq_left ok,Nat.add_mul,Nat.one_mul]
        rw [inc,List.take_add,ih (by omega)]
        change trialPrefix emit t.val ++ selectorChunk K h raw i pair t = trialPrefix emit t.val ++ emit t
        rw [chunks t ok]
        simp only [emit,packetTrial,dite_eq_left ok,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
          List.append_nil,Function.comp_apply]
      · have skip : off (t.val+1) = off t.val := by simp only [off,selectedPrefix_next,ite_eq_right ok,Nat.add_zero]
        rw [skip,ih (by omega)]
        change trialPrefix emit t.val = trialPrefix emit t.val ++ emit t
        simp only [emit,packetTrial,dite_eq_right ok,Option.toList_none,List.flatMap_nil,List.append_nil]
  have all := pre _ le_rfl
  rw [show off (packetTrials n d blocks) = raw.length from (congrArg (· * selectorWidth n K h)
    (selectedPrefix_end i pair)).trans len.symm,List.take_length,trialPrefix_full] at all
  simpa only [commonSelectors,packetVisits,List.filterMap_eq_flatMap_toList,List.flatMap_assoc,emit] using all

/-- Per-trial physical witnesses, including any observed packet-bank property,
glue to a single selector function on this row. Extending it to packets in
other rows uses the same valid trial ordinal, even when there are no selectors. -/
theorem exists_selectors_of_chunks {K h : ℕ} (i : Fin (n+1)) (pair : Symbols d) (raw : List Bool)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (P : Packet n d blocks → Selector n K h → Prop)
    (chunks : ∀ (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t), ∃ x : Selector n K h,
      selectorChunk K h raw i pair t = selectorStream x ∧ P (packetRowEquiv i pair ⟨t,ok⟩).val x) :
    ∃ u : Packet n d blocks → Selector n K h, raw = commonSelectors u i pair ∧
      ∀ p : {p : Packet n d blocks // p.1.1 i = pair}, P p.val (u p.val) := by
  classical
  choose x hit holds using chunks
  let rank (p : Packet n d blocks) := (packetRowEquiv i (p.1.1 i)).symm ⟨p,rfl⟩
  let u (p : Packet n d blocks) := x (rank p).val (rank p).property
  have here (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) :
      u (packetRowEquiv i pair t).val = x t.val t.property := by
    have back : rank (packetRowEquiv i pair t).val = t := (packetRowEquiv i pair).symm_apply_apply t
    exact congrArg (fun z => x z.val z.property) back
  refine ⟨u,raw_eq_commonSelectors_of_chunks u i pair raw len (fun t ok => (hit t ok).trans
    (congrArg selectorStream (here ⟨t,ok⟩)).symm),?_⟩
  intro p
  obtain ⟨t,rfl⟩ := (packetRowEquiv i pair).surjective p
  rw [here]
  exact holds t.val t.property

/-- Accepted per-trial chunks make the literal row decoder succeed on the whole incoming prefix. -/
theorem decodeSelectors_of_chunks {K h : ℕ} (i : Fin (n+1)) (pair : Symbols d) (raw : List Bool)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (chunks : ∀ (t : Fin (packetTrials n d blocks)), packetTrialValid t → ∃ x : Selector n K h,
      selectorChunk K h raw i pair t = selectorStream x) :
    (decodeSelectors n K h (packetVisits blocks i pair).length raw).isSome := by
  obtain ⟨u,rfl,_⟩ := exists_selectors_of_chunks i pair raw len (fun _ _ => True)
    (fun t ok => (chunks t ok).imp (fun _ eq => ⟨eq,trivial⟩))
  rw [commonSelectors_decode]
  rfl


/-- The native trial checks over all strict rows determine exactly one global
selector tuple, including when the declared alphabet has no strict pairs. -/
theorem unique_selectors_of_chunks {K h : ℕ} (i : Fin (n+1)) (raw : Symbols d → List Bool)
    (len : ∀ pair, (raw pair).length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (chunks : ∀ pair (t : Fin (packetTrials n d blocks)), packetTrialValid t → ∃ x : Selector n K h,
      selectorChunk K h (raw pair) i pair t = selectorStream x) :
    ∃! u : Packet n d blocks → Selector n K h, ∀ pair, raw pair = commonSelectors u i pair :=
  (validPrefixes_iff_existsUnique i raw).mp (fun pair => decodeSelectors_of_chunks i pair (raw pair)
    (len pair) (chunks pair))

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRawPacketLoop
section
/-! # Recovering every copied selector chunk from a returning native packet scan

The induction follows the actual cursor and all its valid and skipped trials.
The shared selector prefix and all previously decoded physical packet cells
survive later writes to disjoint packet rectangles. No crossing input appears
in this induction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned OwnedVertex
open CellDispatch Physical.VertexIndex

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem foreign_slot (p q : Packet n d blocks) (ne : p ≠ q) (base : ℕ)
    (j : Fin (selectorWidth n K h)) :
    let stride := bankWidth n b h K s
    let x := bankAt base stride p+j.val
    x < bankAt base stride q ∨ bankAt base stride q+stride ≤ x := by
  intro stride x
  have width : selectorWidth n K h ≤ stride := by dsimp [stride,bankWidth,supplyBase]; omega
  have diff := (fun he => ne (packetIndex_injective he) : packetIndex p ≠ packetIndex q)
  rcases lt_or_gt_of_ne diff with lo | hi
  · have step := Nat.mul_le_mul_right stride lo
    rw [Nat.succ_mul] at step
    exact .inl (by dsimp only [x,bankAt]; have := j.isLt; omega)
  · have step := Nat.mul_le_mul_right stride hi
    rw [Nat.succ_mul] at step
    exact .inr (by dsimp only [x,bankAt]; omega)

private def Seen (i : Fin (n+1)) (p : Symbols d) (base : ℕ) (chunks : Fin (packetTrials n d blocks) → List Bool)
    (k : ℕ) (m : Memory w) : Prop :=
  ∀ t : Fin (packetTrials n d blocks), ∀ ht : packetTrialValid t, t.val < k →
    ∃ u : Selector n K h, chunks t = selectorStream u ∧
      SelectorRead.Stored (readings m) (bankAt base (bankWidth n b h K s) (packetRowEquiv i p ⟨t,ht⟩).val) u

/-- A real returning local packet loop validates every selected raw prefix chunk,
places the same selector in its packet rectangle, and consumes the whole selector
prefix. All exterior source cells and outer low registers survive. -/
theorem rawPacketLoop_return (src : Set ℕ) (i : Fin (n+1)) (pair : Symbols d) (high : Bool)
    (base sel : ℕ) (chunks : Fin (packetTrials n d blocks) → List Bool) (orig : Bank w) (old : Memory w)
    (ready : packetReady (blocks := blocks) i pair (bankWidth n b h K s) base 0 (.ofWords orig old))
    (group : readings orig 3 = (if high then pair.val.2 else pair.val.1).val)
    (axis : readings orig 4 = i.val) (dim : readings orig 5 = n)
    (width : readings orig 8 = selectorWidth n K h) (count : readings orig 9 = Fintype.card (Selector n K h))
    (start : orig 36 = word w sel)
    (positive : 0 < bankWidth n b h K s) (keys : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : base+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ 2^w)
    (source : ∀ p : Packet n d blocks, p.1.1 i = pair → ∀ x ∈ src,
      x < bankAt base (bankWidth n b h K s) p ∨ bankAt base (bankWidth n b h K s) p+bankWidth n b h K s ≤ x)
    (length : ∀ t, packetTrialValid t → (chunks t).length = selectorWidth n K h)
    (bits : ∀ t, packetTrialValid t → Resident src old
      (sel+selectedPrefix (blocks := blocks) i pair t.val*selectorWidth n K h) (chunks t))
    {es t mt} (path : Runs pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) orig old es t mt) :
    (∀ j : Reg, j.val < 24 → j ≠ 18 → t j = orig j) ∧
      t 36 = word w (sel+(2*blocks*(d.choose 2)^n)*selectorWidth n K h) ∧ (∀ x ∈ src, mt x = old x) ∧
      ∀ k : Fin (packetTrials n d blocks), ∀ hk : packetTrialValid k,
        ∃ u : Selector n K h, chunks k = selectorStream u ∧ SelectorRead.Stored (readings mt)
          (bankAt base (bankWidth n b h K s) (packetRowEquiv i pair ⟨k,hk⟩).val) u := by
  let N := packetTrials n d blocks
  let stride := bankWidth n b h K s
  let offset (k : ℕ) := sel+selectedPrefix (blocks := blocks) i pair k*selectorWidth n K h
  let I (r : Bank w) (m : Memory w) := readings r 18 ≤ N ∧
    (∀ j : Reg, j.val < 24 → j ≠ 18 → r j = orig j) ∧ r 36 = word w (offset (readings r 18)) ∧
    (∀ x ∈ src, m x = old x) ∧ Seen (b := b) (h := h) (K := K) (s := s) i pair base chunks (readings r 18) m
  let body := Code.seq (packetCandidate n) (.seq (.ifEq 40 1 (ownedPacket n b h K s) .nop) (.binary .add 18 18 1))
  obtain ⟨r0,r1,r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19⟩ := ready
  have cap : N < 2^w := r19.symm.le.trans_lt (orig 19).isLt
  have step {r : Bank w} {m : Memory w} {gs z mz} (inv : I r m) (lt : r 18 < r 19)
      (run : Runs pub mac body r m gs z mz) : I z mz := by
    obtain ⟨_,persistent,selector,oldWords,seen⟩ := inv
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (persistent j hj hn)
    have bound : readings r 19 = N := (low _ (by decide) (by decide)).trans r19
    let k : Fin N := ⟨readings r 18,bound ▸ lt⟩
    let dest := base+trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val k.val*stride
    have space : dest+stride ≤ 2^w := by
      have hb := Nat.mul_le_mul_right stride (trialPacketIndex_lt i pair k)
      rw [Nat.succ_mul] at hb
      dsimp only [dest]
      change base+(d*d)^(n+1)*2*blocks*stride ≤ 2^w at room
      omega
    obtain ⟨_,v,mv,_,_,candidate,tail⟩ := seq_split run
    obtain ⟨_,y,my,_,_,branch,inc⟩ := seq_split tail
    have tested := (packetCandidate_run pub mac r m i pair k
      ((low _ (by decide) (by decide)).trans r0) ((low _ (by decide) (by decide)).trans r1)
      ((low _ (by decide) (by decide)).trans r2) ((low _ (by decide) (by decide)).trans r10)
      ((low _ (by decide) (by decide)).trans r11) ((low _ (by decide) (by decide)).trans r12)
      ((low _ (by decide) (by decide)).trans r13) ((low _ (by decide) (by decide)).trans r14)
      ((low _ (by decide) (by decide)).trans r15) ((low _ (by decide) (by decide)).trans r16)
      ((low _ (by decide) (by decide)).trans r17) rfl positive ((Nat.lt_add_of_pos_right positive).trans_le space)).asTest
        (packetCandidate_deterministic n)
    obtain ⟨addr,ori,_,flag,hold,same⟩ := (tested.sound candidate).2
    have keepV (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := (Fin.ext (hold j hj)).trans (persistent j hj hn)
    have srcV x hx := (Fin.ext (congrFun same x)).trans (oldWords x hx)
    have vsel := (candidate.keepsReg (packetCandidate_frame n).2.1).trans selector
    have unit : readings v 1 = 1 := (congrArg Fin.val (keepV _ (by decide) (by decide))).trans r1
    have eqFlag : v 40 = v 1 ↔ packetTrialValid k := by
      rw [Fin.ext_iff]
      change readings v 40 = readings v 1 ↔ _
      have fl : readings v 40 = if packetTrialValid k then 1 else 0 := flag
      by_cases ok : packetTrialValid k <;> simp [fl,unit,ok]
    have bump : Runs pub mac (.binary .add 18 18 1) y my [tick w] (bumpBank y 18) my := Runs.localStep _ rfl rfl
    obtain ⟨_,hz,hmz⟩ := inc.unique_of_deterministic (by decide) bump
    subst z
    subst mz
    obtain ⟨_,_,chosen⟩ := eq_split branch
    have advance (keep : ∀ j : Reg, j.val < 24 → y j = v j) :
        readings (bumpBank y 18) 18 = k.val+1 ∧
        ∀ j : Reg, j.val < 24 → j ≠ 18 → bumpBank y 18 j = orig j := by
      have h18 : readings y 18 = k.val := (congrArg Fin.val (keep 18 (by decide))).trans (hold 18 (by decide))
      have h1 : readings y 1 = 1 := (congrArg Fin.val (keep 1 (by decide))).trans unit
      refine ⟨?_,fun j hj hn => (Function.update_of_ne hn ..).trans ((keep j hj).trans (keepV j hj hn))⟩
      change ((bumpBank y 18) 18).val = k.val+1
      simp only [bumpBank,Function.update_self,Fin.val_add]
      change (y 18).val = k.val at h18
      change (y 1).val = 1 at h1
      rw [h18,h1,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt k.isLt cap)]
    by_cases ok : packetTrialValid k
    · rw [ite_eq_left (eqFlag.mpr ok)] at chosen
      let p := (packetRowEquiv i pair ⟨k,ok⟩).val
      have pr : p.1.1 i = pair := (packetRowEquiv i pair ⟨k,ok⟩).property
      have position : dest = bankAt base stride p := by dsimp only [dest,bankAt,p]; rw [trialPacketIndex_eq i pair ⟨k,ok⟩]
      have owner : OwnerInput (K := K) (h := h) p i high v := by
        refine ⟨pr ▸ (congrArg Fin.val (keepV 15 (by decide) (by decide))).trans r15,?_,?_,
          (congrArg Fin.val (keepV 4 (by decide) (by decide))).trans axis,
          (congrArg Fin.val (keepV 5 (by decide) (by decide))).trans dim,
          (congrArg Fin.val (keepV 8 (by decide) (by decide))).trans width,
          (congrArg Fin.val (keepV 9 (by decide) (by decide))).trans count⟩
        · exact ori.trans (selected_fields i pair k ok).2.2.1.symm
        · rw [groupSymbol,pr]
          exact (congrArg Fin.val (keepV 3 (by decide) (by decide))).trans group
      have wfit : selectorWidth n K h ≤ stride := by dsimp [stride,bankWidth,supplyBase]; omega
      obtain ⟨u,spelling,stored,next,keep,away⟩ := rawPacket_return src p i high (chunks k) (length k ok)
        (offset k.val) (bankAt base stride p) v mv owner vsel (position ▸ addr) keys (position ▸ space)
        ((bits k ok).congr srcV) (fun j hj he => by
          have side := source p pr _ he
          rw [length k ok] at hj
          change _ < bankAt base stride p ∨ bankAt base stride p+stride ≤ _ at side
          omega) chosen
      obtain ⟨adv,persist⟩ := advance (fun j hj => keep j (by omega))
      refine ⟨adv ▸ k.isLt,persist,?_,fun x hx => (away x (source p pr x hx)).trans (srcV x hx),?_⟩
      · change y 36 = word w (offset (readings (bumpBank y 18) 18))
        rw [adv]
        simpa only [offset,selectedPrefix_next,ite_eq_left ok,Nat.succ_mul,Nat.add_assoc] using next
      · intro a ha prev
        change a.val < readings (bumpBank y 18) 18 at prev
        rw [adv] at prev
        by_cases eqn : a=k
        · subst a; exact ⟨u,spelling,stored⟩
        have lt : a.val < k.val := by have := (Fin.val_ne_of_ne eqn); omega
        obtain ⟨prior,word,held⟩ := seen a ha lt
        refine ⟨prior,word,fun j => ?_⟩
        let a' := (packetRowEquiv i pair ⟨a,ha⟩).val
        have diff : a' ≠ p := fun eqn' => eqn (congrArg Subtype.val ((packetRowEquiv i pair).injective (Subtype.ext eqn')))
        exact (congrArg Fin.val (away _ (foreign_slot a' p diff base j))).trans ((congrFun same _).trans (held j))
    · rw [ite_eq_right (eqFlag.not.mpr ok)] at chosen
      have nop : Runs pub mac .nop v mv [tick w] v mv := Runs.localStep _ rfl rfl
      obtain ⟨_,eqR,eqM⟩ := chosen.unique_of_deterministic (by decide) nop
      subst y
      subst my
      obtain ⟨adv,persist⟩ := advance (fun _ _ => rfl)
      refine ⟨adv ▸ k.isLt,persist,?_,srcV,?_⟩
      · change v 36 = word w (offset (readings (bumpBank v 18) 18))
        rw [adv]
        simpa only [offset,selectedPrefix_next,ite_eq_right ok,Nat.add_zero] using vsel
      · intro a ha prev
        change a.val < readings (bumpBank v 18) 18 at prev
        rw [adv] at prev
        have ne : a ≠ k := fun eqn => ok (eqn ▸ ha)
        have lt : a.val < k.val := by have := Fin.val_ne_of_ne ne; omega
        obtain ⟨prior,word,held⟩ := seen a ha lt
        exact ⟨prior,word,fun j => (congrFun same _).trans (held j)⟩
  have initial : I orig old := by
    refine ⟨by rw [show readings orig 18 = 0 from r18]; exact Nat.zero_le _,
      fun _ _ _ => rfl,?_,fun _ _ => rfl,?_⟩
    · simpa [offset,show readings orig 18 = 0 from r18,selectedPrefix] using start
    · intro k _ hk
      change k.val < readings orig 18 at hk
      rw [show readings orig 18 = 0 from r18] at hk
      exact (Nat.not_lt_zero _ hk).elim
  obtain ⟨result,done⟩ := path.while_invariant 18 19 body I step rfl initial
  obtain ⟨bound,keep,cursor,words,seen⟩ := result
  have end19 : (t 19).val = N := (congrArg Fin.val (keep 19 (by decide) (by decide))).trans r19
  have final : readings t 18 = N := bound.antisymm (end19.symm.le.trans (le_of_not_gt done))
  exact ⟨keep,by simpa only [offset,final,N,selectedPrefix_end] using cursor,words,fun k hk => seen k hk (final ▸ k.isLt)⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRawPacketStage
section
/-! # Raw selector observations from the actual packet-stage entry frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned OwnedVertex

variable {w n b h K s : ℕ}

/-- The real setup and the returning packet scan reveal each native selector
chunk. The observations do not presuppose any selector tuple. -/
theorem rawPacketStage_chunks (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (src : Set ℕ) (i : Fin (n+1)) (pair : Symbols l.d) (high : Bool)
    (sel : ℕ) (chunks : Fin (packetTrials n l.d l.blocks) → List Bool) (r : Bank w) (m : Memory w)
    (entry : Entry i pair.val.1 pair.val.2 r) (group : readings r 3 = (if high then pair.val.2 else pair.val.1).val)
    (start : r 36 = word w sel) (loaded : l.Loaded n (readings pub) (readings m))
    (fit : PacketRoom l w n b h K s (pub 0).val)
    (source : ∀ p : Packet n l.d l.blocks, p.1.1 i = pair → ∀ x ∈ src,
      x < bankAt l.bank (bankWidth n b h K s) p ∨ bankAt l.bank (bankWidth n b h K s) p+bankWidth n b h K s ≤ x)
    (length : ∀ t, packetTrialValid t → (chunks t).length = selectorWidth n K h)
    (bits : ∀ t, packetTrialValid t → Resident src m
      (sel+selectedPrefix (blocks := l.blocks) i pair t.val*selectorWidth n K h) (chunks t))
    {es t mt} (path : Runs pub mac (packetStage n b h K s) r m es t mt) :
    Keeps r t ∧ t 36 = word w (sel+(2*l.blocks*(l.d.choose 2)^n)*selectorWidth n K h) ∧
      (∀ x ∈ src, mt x = m x) ∧
      ∀ k : Fin (packetTrials n l.d l.blocks), ∀ hk : packetTrialValid k,
        ∃ u : Selector n K h, chunks k = selectorStream u ∧ SelectorRead.Stored (readings mt)
          (bankAt l.bank (bankWidth n b h K s) (packetRowEquiv i pair ⟨k,hk⟩).val) u := by
  obtain ⟨v,mv,_,_,_,setup,scan⟩ := Runs.seq_iff.mp path
  have count : Fintype.card (Selector n K h) < 2^w := (le_max_left ..).trans_lt fit.keys
  have width : selectorWidth n K h < 2^w := (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)).trans_lt count
  have first := (OwnedRowSetup.packet_run pub mac r m l i pair b h K s loaded fit.layout
    fit.trials width count fit.stride entry.zero entry.one entry.axis entry.left entry.right).asTest
    (OwnedRowSetup.packet_deterministic ..)
  obtain ⟨ready,dim,bitsAt,countAt,keep,mem⟩ := (first.sound setup).2
  have hm : mv = m := funext fun j => Fin.ext (congrFun mem j)
  subst mv
  obtain ⟨low,rest⟩ := rawPacketLoop_return src i pair high l.bank sel chunks v m ready
    ((keep 3 (by decide)).trans group) ((keep 4 (by decide)).trans entry.axis) dim bitsAt countAt
    ((Fin.ext (keep 36 (by decide))).trans start) fit.positive fit.keys fit.bank source length bits scan
  exact ⟨keeps_setup_loop keep low,rest⟩

/-- The raw selector prefix at the directed physical address is the exact encoding
of a recovered packet tuple on this row. This follows from an arbitrary returning
packet stage even if its declared crossing length or crossing words are wrong. -/
theorem rawPacketStage_return (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (src : Set ℕ) (i : Fin (n+1)) (pair : Symbols l.d) (high : Bool)
    (sel : ℕ) (raw : List Bool) (r : Bank w) (m : Memory w)
    (entry : Entry i pair.val.1 pair.val.2 r) (group : readings r 3 = (if high then pair.val.2 else pair.val.1).val)
    (start : r 36 = word w sel) (loaded : l.Loaded n (readings pub) (readings m))
    (fit : PacketRoom l w n b h K s (pub 0).val)
    (source : ∀ p : Packet n l.d l.blocks, p.1.1 i = pair → ∀ x ∈ src,
      x < bankAt l.bank (bankWidth n b h K s) p ∨ bankAt l.bank (bankWidth n b h K s) p+bankWidth n b h K s ≤ x)
    (len : raw.length = 2*l.blocks*(l.d.choose 2)^n*selectorWidth n K h) (bits : Resident src m sel raw)
    {es t mt} (path : Runs pub mac (packetStage n b h K s) r m es t mt) :
    Keeps r t ∧ t 36 = word w (sel+raw.length) ∧ (∀ x ∈ src, mt x = m x) ∧
      ∃ S : Packet n l.d l.blocks → Selector n K h, raw = commonSelectors S i pair ∧
        ∀ p : Packet n l.d l.blocks, p.1.1 i = pair →
          SelectorRead.Stored (readings mt) (bankAt l.bank (bankWidth n b h K s) p) (S p) := by
  let offset (t : Fin (packetTrials n l.d l.blocks)) := selectedPrefix (blocks := l.blocks) i pair t.val*selectorWidth n K h
  have size := selectorChunk_fits K h raw i pair len
  obtain ⟨control,endSel,keep,checked⟩ := rawPacketStage_chunks pub mac l src i pair high sel
    (selectorChunk K h raw i pair) r m entry group start loaded fit source
    (fun t ht => rawChunk_length raw (offset t) _ (size t ht))
    (fun t ht => bits.chunk (offset t) _ ((Nat.le_add_right ..).trans (size t ht))) path
  obtain ⟨S,encoded,stored⟩ := exists_selectors_of_chunks i pair raw len
    (fun p u => SelectorRead.Stored (readings mt) (bankAt l.bank (bankWidth n b h K s) p) u) checked
  exact ⟨control,len.symm ▸ endSel,keep,S,encoded,fun p hp => stored ⟨p,hp⟩⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end
