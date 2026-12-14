-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0309x2
import OAI.Fused.B0254
import OAI.Fused.B0280x0

-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexCapacity
section
/-! # Exact capacity of the owned vertex directory

The cursor charges only valid packet trials. At the end of the row the
number of charged packets is precisely the physical strict-pair count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.Owned Finset

variable {n d blocks : ℕ}

/-- Number of physically selected packets before a local counter. -/
def selectedPrefix (i : Fin (n+1)) (pair : Symbols d) (k : ℕ) : ℕ :=
  ∑ j ∈ range k, (packetAtNat (blocks := blocks) i pair j).isSome.toNat

/-- The cursor reflects precisely the emitted triples at every intermediate trial. -/
theorem rowImage_cursor (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) (k : ℕ) :
    (rowImage (blocks := blocks) i pair high base stride width out initial k).1 =
      out + selectedPrefix (blocks := blocks) i pair k * (3*2^n) := by
  induction k with
  | zero => simp [rowImage, selectedPrefix]
  | succ k ih =>
    rw [rowImage]
    have hs : selectedPrefix (blocks := blocks) i pair (k+1) =
        selectedPrefix (blocks := blocks) i pair k + (packetAtNat (blocks := blocks) i pair k).isSome.toNat :=
      sum_range_succ ..
    rw [hs]
    cases h : packetAtNat (blocks := blocks) i pair k with
    | none => simpa using ih
    | some p => simp [appendPacket,ih,Nat.add_mul,Nat.add_assoc]

/-- The final number of selected packets equals the explicit physical row cardinality. -/
theorem selectedPrefix_end (i : Fin (n+1)) (pair : Symbols d) :
    selectedPrefix (blocks := blocks) i pair (packetTrials n d blocks) = 2*blocks*(d.choose 2)^n := by
  unfold selectedPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  have part (t : Fin (packetTrials n d blocks)) :
      (packetAtNat (blocks := blocks) i pair t.val).isSome.toNat = if packetTrialValid t then 1 else 0 := by
    by_cases h : packetTrialValid t <;> simp [packetAtNat,packetTrial,t.isLt,h]
  simp_rw [part]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype]
  exact (Fintype.card_congr (packetRowEquiv i pair)).trans (card_packets_row i pair)

/-- Any one selected packet and all earlier output records fit inside the
exact row-sized buffer. -/
theorem selectedPrefix_capacity (i : Fin (n+1)) (pair : Symbols d)
    (t : Fin (packetTrials n d blocks)) (h : packetTrialValid t) :
    selectedPrefix (blocks := blocks) i pair t.val + 1 ≤ 2*blocks*(d.choose 2)^n := by
  rw [← selectedPrefix_end i pair]
  have e : selectedPrefix (blocks := blocks) i pair (t.val+1) =
      selectedPrefix (blocks := blocks) i pair t.val + 1 := by
    unfold selectedPrefix
    rw [sum_range_succ, (selected_fields i pair t h).1]
    rfl
  rw [← e]
  apply sum_le_sum_of_subset_of_nonneg (range_mono t.isLt)
  exact fun _ _ _ => Nat.zero_le _

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexRow
section
/-! # A full native directory of all vertices incident to one packet row

The candidate loop visits one strict unordered symbol row. On a selected
packet it validates the stored selector and appends the vertices at the
team's designated lower or upper group. The proof tracks the shared memory
after every counter, including skipped counter positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.Owned Cube.Physical.VertexIndex VPVNP.BurstRAM
open RoutingISA.Owned

variable {n d blocks w : ℕ}

/-- Native vertex directory writer for a team endpoint of one strict row. -/
def vertexRow (n : ℕ) : Code := rowLoop (packetCandidate n) vertexCallback

private def At (orig : Reg → ℕ) (cursor : ℕ) (img : ℕ × (ℕ → ℕ)) (z : NatState) : Prop :=
  (∀ j : Reg, j.val < 24 → j ≠ 7 → j ≠ 18 → z.reg j = orig j) ∧
  z.reg 7 = img.1 ∧ z.reg 18 = cursor ∧ z.mem = img.2

private theorem advanceAt {orig : Reg → ℕ} {k : ℕ} {img : ℕ × (ℕ → ℕ)} {z : NatState}
    (h : At orig k img z) : At orig (k+1) img (increment 18 z) := by
  obtain ⟨rest,out,cursor,mem⟩ := h
  refine ⟨fun j hj h7 h18 => (Function.update_of_ne h18 ..).trans (rest j hj h7 h18),?_,?_,mem⟩
  · simpa (config := {decide := true}) [increment] using out
  · simp [increment,cursor]

/-- The native row returns exactly for binary, in-range selectors on all its
physical packets. It outputs the full half-cube directory, preserving the
input bank, and advances by three words per emitted vertex. -/
theorem vertexRow_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride out width count : ℕ)
    (s : Bank w) (m : Memory w) (ready : packetReady (blocks := blocks) i pair stride base 0 (.ofWords s m))
    (group : readings s 3 = (if high then pair.val.2 else pair.val.1).val)
    (coord : readings s 4 = i.val) (dim : readings s 5 = n) (output : readings s 7 = out)
    (bits : readings s 8 = width) (choices : readings s 9 = count)
    (hs : 0 < stride) (word : width ≤ w) (widthFit : width ≤ stride)
    (bankRoom : base + (d*d)^(n+1)*2*blocks*stride ≤ out)
    (directoryRoom : out+(2*blocks*(d.choose 2)^n)*(3*2^n) < 2^w)
    (loopFit : packetTrials n d blocks < 2^w) (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    TestRun pub macros (vertexRow n) s m
      ((∑ t : Fin (packetTrials n d blocks),
        (6*n+22 + if packetTrialValid t then 2+emitPacketCost n width else 1))+1)
      (∀ p : Packet n d blocks, p.1.1 i = pair →
        SelectorRead.Valid (readings m) (bankAt base stride p) width count) fun z =>
      z.mem = (rowImage (blocks := blocks) i pair high base stride width out (readings m) (packetTrials n d blocks)).2 ∧
      z.reg 7 = out+(2*blocks*(d.choose 2)^n)*(3*2^n) ∧
      z.reg 18 = packetTrials n d blocks ∧
      ∀ j : Reg, j.val < 24 → j ≠ 7 → j ≠ 18 → z.reg j = readings s j := by
  let N := packetTrials n d blocks
  let img := rowImage (blocks := blocks) i pair high base stride width out (readings m)
  let I k := At (readings s) k (img k)
  let addr (t : Fin N) := base + trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val * stride
  let good (t : Fin N) := SelectorRead.Valid (readings m) (addr t) width count
  have outFit : out < 2^w := by omega
  have space (t : Fin N) : addr t + width ≤ out := by
    have b := Nat.mul_le_mul_right stride (trialPacketIndex_lt i pair t)
    rw [Nat.succ_mul] at b
    dsimp only [addr]
    omega
  have stable : stableLow I := by
    intro k z y ⟨rest,h7,h18,mem⟩ hl hm
    exact ⟨fun j hj a b => (hl j hj).trans (rest j hj a b), (hl 7 (by decide)).trans h7,
      (hl 18 (by decide)).trans h18, hm.trans mem⟩
  rcases ready with ⟨r0,r1,r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19⟩
  have regs k z (hi : I k z) : packetReady (blocks := blocks) i pair stride base k z := by
    obtain ⟨keep,_,cursor,_⟩ := hi
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cursor,?_⟩ <;>
      apply Eq.trans (keep _ (by decide) (by decide) (by decide)) <;> assumption
  have visit (t : Fin N) (h : packetTrialValid t) u mu (hi : I t.val (.ofWords u mu))
      (atPacket : packetAt i pair stride base t (.ofWords u mu)) :
      TestRun pub macros vertexCallback u mu (2+emitPacketCost n width) (good t) (nextAt I 18 t.val) := by
    obtain ⟨rest,outPtr,cursor,mem⟩ := hi
    let p := (packetRowEquiv i pair ⟨t,h⟩).val
    obtain ⟨found,row,orient,rank⟩ := selected_fields i pair t h
    change packetAtNat i pair t.val = some p at found
    have haddr : addr t = bankAt base stride p := congrArg (fun q => base+q*stride) rank
    obtain ⟨hb,ho,_⟩ := atPacket
    have frame := (rowImage_frame (blocks := blocks) i pair high base stride width out (readings m) t.val).2
    have agree (j : ℕ) (hj : j < width) : readings mu (addr t+j) = readings m (addr t+j) :=
      (congrFun mem _).trans (frame _ (by have := space t; omega))
    have congruence := selector_read_congr (count := count) agree
    have countFit := Nat.mul_le_mul_right (3*2^n) (selectedPrefix_capacity i pair t h)
    rw [Nat.add_mul,one_mul] at countFit
    have outputFit : (img t.val).1+3*2^n < 2^w := by
      dsimp only [img]
      rw [rowImage_cursor]
      omega
    have g : readings u 3 = (groupSymbol p i high).val := by
      rw [groupSymbol,row]
      exact (rest 3 (by decide) (by decide) (by decide)).trans group
    have upper : readings u 15 = (p.1.1 i).val.2.val := by
      rw [row]
      exact (rest 15 (by decide) (by decide) (by decide)).trans r15
    have run := vertexCallback_run (pub := pub) (macros := macros) p i high u mu upper (ho.trans orient.symm)
      g ((rest 4 (by decide) (by decide) (by decide)).trans coord)
      ((rest 5 (by decide) (by decide) (by decide)).trans dim) hb outPtr
      ((rest 8 (by decide) (by decide) (by decide)).trans bits)
      ((rest 9 (by decide) (by decide) (by decide)).trans choices) word ((space t).trans outFit.le)
      outputFit indices small
    apply run.mono le_rfl congruence.2
    rintro z ⟨newPtr,newMem,keep⟩
    have next : img (t.val+1) = appendPacket i high base stride width (readings m) p (img t.val) := by
      dsimp only [img]
      rw [rowImage,found]
    refine ⟨(keep 1 (by decide) (by decide)).trans ((rest 1 (by decide) (by decide) (by decide)).trans r1),
      (keep 18 (by decide) (by decide)).trans cursor, advanceAt ?_⟩
    refine ⟨fun j hj h7 h18 => (keep j hj h7).trans (rest j hj h7 h18), ?_,
      (keep 18 (by decide) (by decide)).trans cursor, ?_⟩
    · rw [next]; exact newPtr
    · rw [next]
      change z.mem = image _ _ _ _ _ _ _
      change z.mem = image (img t.val).1 (addr t) (SelectorRead.decoded (readings mu) (addr t) width).val
        (2^i.val) (ownerBit i p.1.2 high).toNat (readings mu) (2^n) at newMem
      change readings mu = (img t.val).2 at mem
      rw [congruence.1,mem,haddr] at newMem
      exact newMem
  have skip (t : Fin N) (h : ¬packetTrialValid t) z (hz : I t.val z) :
      I (t.val+1) (increment 18 z) := by
    have same : img (t.val+1) = img t.val := by simp [img,rowImage,packetAtNat,packetTrial,h]
    change At _ _ (img (t.val+1)) _
    rw [same]
    exact advanceAt hz
  have start : I 0 (.ofWords s m) := ⟨fun _ _ _ _ => rfl,output,r18,rfl⟩
  have run := packetRow_run pub macros i pair stride base vertexCallback (fun _ => 2+emitPacketCost n width)
    good I stable regs loopFit hs (fun t => (Nat.le_add_right _ _).trans_lt ((space t).trans_lt outFit)) visit skip s m start
  apply run.mono le_rfl ?_ ?_
  · constructor
    · intro chk p hp
      let t := (packetRowEquiv i pair).symm ⟨p,hp⟩
      have he : (packetRowEquiv i pair t).val = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
      have k := trialPacketIndex_eq i pair t
      rw [he] at k
      simpa only [good,addr,k,bankAt] using chk t.val t.property
    · intro chk t ht
      let p := packetRowEquiv i pair ⟨t,ht⟩
      simpa only [good,addr,trialPacketIndex_eq i pair ⟨t,ht⟩,bankAt,p] using chk p.val p.property
  · rintro z ⟨rest,pointer,cursor,mem⟩
    exact ⟨mem,pointer.trans ((rowImage_cursor i pair high base stride width out (readings m) N).trans
      (congrArg (fun k => out+k*(3*2^n)) (selectedPrefix_end i pair))),cursor,rest⟩

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexReadout
section
/-! # Recovering the physical origin of every emitted vertex record

The compact packet rank counts successful earlier trials. Multiplying it
by the half-cube size and adding the local vertex rank gives the triple's
actual location in the owned directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.Owned Cube.Physical.VertexIndex Finset

variable {n d blocks : ℕ}

private theorem retain (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) {k l : ℕ} (hkl : k ≤ l) :
    let st := rowImage (blocks := blocks) i pair high base stride width out initial
    (st k).1 ≤ (st l).1 ∧ ∀ a < (st k).1, (st l).2 a = (st k).2 a := by
  induction hkl with
  | refl => exact ⟨le_rfl,fun _ _ => rfl⟩
  | @step l _ ih =>
    dsimp only at ih ⊢
    rw [rowImage]
    cases h : packetAtNat (blocks := blocks) i pair l with
    | none => exact ih
    | some p =>
      refine ⟨Nat.le_add_right_of_le ih.1,fun a ha => ?_⟩
      exact (image_outside _ _ _ _ _ _ _ a (.inl (ha.trans_le ih.1))).trans (ih.2 a ha)

/-- In the completed row, the three words at each dense rank are the bank of
the specified packet, its stored selector, and the canonical index of the
specified vertex at the local grouping symbol. -/
theorem rowImage_at (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) (t : Fin (packetTrials n d blocks)) (h : packetTrialValid t) (j : Fin (2^n)) :
    let p := (packetRowEquiv i pair ⟨t,h⟩).val
    let bank := bankAt base stride p
    let sel := (SelectorRead.decoded initial bank width).val
    let a := out+3*(selectedPrefix (blocks := blocks) i pair t.val * 2^n+j.val)
    let M := (rowImage (blocks := blocks) i pair high base stride width out initial (packetTrials n d blocks)).2
    M a = bank ∧ M (a+1) = sel ∧ M (a+2) = (Tally.vertexOrder (n+1) (owned p i high j).val).val := by
  intro p bank sel a M
  let img := rowImage (blocks := blocks) i pair high base stride width out initial
  let v := img t.val
  have here : img (t.val+1) = appendPacket i high base stride width initial p v := by
    dsimp only [img]
    rw [rowImage, (selected_fields i pair t h).1]
  have ca : a = v.1+3*j.val := by
    dsimp only [a,v,img]
    rw [rowImage_cursor]
    ring
  have keep : ∀ a < (img (t.val+1)).1, (img (packetTrials n d blocks)).2 a = (img (t.val+1)).2 a :=
    (retain (blocks := blocks) i pair high base stride width out initial (k := t.val+1) (l := packetTrials n d blocks) t.isLt).2
  have below : a+2 < (img (t.val+1)).1 := by
    rw [here,ca]
    change _ < v.1+3*2^n
    have := j.isLt
    omega
  change (img _).2 a = _ ∧ (img _).2 (a+1) = _ ∧ (img _).2 (a+2) = _
  rw [keep a (by omega),keep (a+1) (by omega),keep (a+2) below,here,ca]
  obtain ⟨x,y,_⟩ := image_at j.isLt v.1 bank sel (2^i.val) (ownerBit i p.1.2 high).toNat v.2
  exact ⟨x,y,image_vertex p i high j v.1 bank sel v.2⟩

private theorem prefix_mono (i : Fin (n+1)) (pair : Symbols d) {k l : ℕ} (h : k ≤ l) :
    selectedPrefix (blocks := blocks) i pair k ≤ selectedPrefix (blocks := blocks) i pair l :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => Nat.zero_le _

/-- The counter's emitted prefix ranks enumerate every compact packet slot
exactly once. The inverse exists because the strict row cardinality is exact. -/
noncomputable def densePacketEquiv (i : Fin (n+1)) (pair : Symbols d) :
    {t : Fin (packetTrials n d blocks) // packetTrialValid t} ≃ Fin (2*blocks*(d.choose 2)^n) := by
  let rank (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) : Fin (2*blocks*(d.choose 2)^n) :=
    ⟨selectedPrefix (blocks := blocks) i pair t.val.val,selectedPrefix_capacity i pair t.val t.property⟩
  refine Equiv.ofBijective rank ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro x y e
    have strict (u v : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) (h : u.val < v.val) :
        (rank u).val < (rank v).val := by
      have step : selectedPrefix (blocks := blocks) i pair (u.val.val+1) =
          selectedPrefix (blocks := blocks) i pair u.val.val+1 := by
        unfold selectedPrefix
        rw [sum_range_succ, (selected_fields i pair u.val u.property).1]
        rfl
      have le := prefix_mono (blocks := blocks) i pair (k := u.val.val+1) (l := v.val.val) h
      change selectedPrefix (blocks := blocks) i pair u.val.val < _
      rwa [step] at le
    obtain h | h | h := lt_trichotomy x.val y.val
    · exact ((strict x y h).ne (congrArg Fin.val e)).elim
    · exact Subtype.ext h
    · exact ((strict y x h).ne (congrArg Fin.val e.symm)).elim
  · exact (Fintype.card_congr (packetRowEquiv i pair)).trans ((card_packets_row i pair).trans (Fintype.card_fin _).symm)

/-- The equivalence uses the numeric prefix seen by the executable loop. -/
theorem densePacketEquiv_val (i : Fin (n+1)) (pair : Symbols d)
    (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) :
    (densePacketEquiv i pair t).val = selectedPrefix (blocks := blocks) i pair t.val.val := rfl

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeVisits
section
/-! # The actual packet and vertex ordinals of a native team directory

Strict grouping rows enumerate dense successful packet-trial ranks followed
by the local half-cube vertex rank. The team's square traversal keeps exactly
the directed rows whose first symbol it owns. A co-located pair visits the
two disjoint half-cubes in their corresponding ordered rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeVisits

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Physical.VertexIndex RoutingISA.OwnedVertex
open scoped Classical

variable {n d : ℕ}

/-- Number of successfully decoded packet trials on a strict symbol pair. -/
def packets (n d blocks : ℕ) := 2*blocks*(d.choose 2)^n

/-- Chronological dense packet rank of the executable row, in both directions. -/
noncomputable def packet (axis : Fin (n+1)) (pair : Symbols d) (blocks : ℕ) :
    Fin (packets n d blocks) ≃ {p : Packet n d blocks // p.1.1 axis=pair} :=
  (densePacketEquiv axis pair).symm.trans (packetRowEquiv axis pair)

private def vertexPair (axis : Fin (n+1)) (high : Bool) {blocks : ℕ} (p : Packet n d blocks) (j : Fin (2^n)) :=
  (p,(owned p axis high j).val)

private noncomputable def atPair (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (xy : Fin (packets n d blocks) × Fin (2^n)) :=
  vertexPair axis high (packet axis pair blocks xy.1).val xy.2

/-- The emitted triple at a fixed compact packet/vertex rank. -/
noncomputable def atRank (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (i : Fin (packets n d blocks * 2^n)) : Packet n d blocks × Vertex (n+1) :=
  atPair axis pair high blocks (finProdFinEquiv.symm i)

private theorem at_coordinates (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (x : Fin (packets n d blocks)) (u : Fin (2^n)) :
    atRank axis pair high blocks (finProdFinEquiv (x,u)) = vertexPair axis high (packet axis pair blocks x).val u := by
  unfold atRank
  rw [Equiv.symm_apply_apply]
  rfl

/-- The exact fixed-length list appended by the strict native vertex emitter. -/
noncomputable def row (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ) :
    List (Packet n d blocks × Vertex (n+1)) := List.ofFn (atRank axis pair high blocks)

/-- Recover the genuine local rank from a packet and vertex in this directed row. -/
noncomputable def rank (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (p : Packet n d blocks) (v : Vertex (n+1)) (hp : p.1.1 axis = pair)
    (hv : vertexLabel p v axis = groupSymbol p axis high) : Fin (packets n d blocks * 2^n) :=
  finProdFinEquiv ((packet axis pair blocks).symm ⟨p,hp⟩,(owned p axis high).symm ⟨v,hv⟩)

private theorem at_rank (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (p : Packet n d blocks) (v : Vertex (n+1)) (hp : p.1.1 axis = pair)
    (hv : vertexLabel p v axis = groupSymbol p axis high) :
    atRank axis pair high blocks (rank axis pair high blocks p v hp hv) = (p,v) := by
  unfold rank
  rw [at_coordinates,(packet axis pair blocks).apply_symm_apply,vertexPair,(owned p axis high).apply_symm_apply]

/-- This local list contains the true vertex exactly on its packet's grouping
pair and the selected side, regardless of the orientation bit. -/
theorem mem_row (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (pv : Packet n d blocks × Vertex (n+1)) :
    pv ∈ row axis pair high blocks ↔ pv.1.1.1 axis=pair ∧ vertexLabel pv.1 pv.2 axis=groupSymbol pv.1 axis high := by
  rw [row,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    let parts := finProdFinEquiv.symm i
    let p := packet axis pair blocks parts.1
    exact ⟨p.property,(owned p.val axis high parts.2).property⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨_,at_rank axis pair high blocks pv.1 pv.2 h₁ h₂⟩

theorem row_nodup (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ) :
    (row axis pair high blocks).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j hij
  -- Reindex the source indices by the actual product order used by the loop.
  obtain ⟨i',rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨j',rfl⟩ := finProdFinEquiv.surjective j
  rcases i' with ⟨x,u⟩; rcases j' with ⟨y,v⟩
  rw [at_coordinates,at_coordinates] at hij
  simp only [vertexPair,Prod.mk.injEq] at hij
  obtain ⟨px,pv⟩ := hij
  obtain rfl : x=y := (packet axis pair blocks).injective (Subtype.ext px)
  obtain rfl : u=v := (owned _ axis high).injective (Subtype.ext pv)
  rfl

/-- The unique ordered grouping pair assigned to the given packet vertex. -/
def key (axis : Fin (n+1)) {blocks : ℕ} (pv : Packet n d blocks × Vertex (n+1)) : Fin d × Fin d :=
  if cornerBits pv.1 pv.2 axis then (pv.1.1.1 axis).val.swap else (pv.1.1.1 axis).val

theorem key_fst (axis : Fin (n+1)) {blocks : ℕ} (pv : Packet n d blocks × Vertex (n+1)) :
    (key axis pv).1 = vertexLabel pv.1 pv.2 axis := by simp [key,vertexLabel]; split <;> rfl

private theorem key_pair (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) {blocks : ℕ}
    (pv : Packet n d blocks × Vertex (n+1)) :
    key axis pv = (if high then pair.val.swap else pair.val) ↔
      pv.1.1.1 axis=pair ∧ vertexLabel pv.1 pv.2 axis = groupSymbol pv.1 axis high := by
  let z := pv.1.1.1 axis
  change (if cornerBits pv.1 pv.2 axis then z.val.swap else z.val) = (if high then pair.val.swap else pair.val) ↔
    z=pair ∧ (if cornerBits pv.1 pv.2 axis then z.val.2 else z.val.1) = (if high then z.val.2 else z.val.1)
  have zlt := z.property
  have plt := pair.property
  cases hb : cornerBits pv.1 pv.2 axis <;> cases high <;> simp only [Bool.false_eq_true,ite_false,ite_true, and_true]
  · exact Subtype.val_inj
  · constructor
    · intro e
      have bad := congrArg (fun v : Fin d × Fin d => v.1<v.2) e
      change (z.val.1 < z.val.2) = (pair.val.2 < pair.val.1) at bad
      exact (plt.not_gt (bad.mp zlt)).elim
    · exact fun hh => (zlt.ne hh.2).elim
  · constructor
    · intro e
      have bad := congrArg (fun v : Fin d × Fin d => v.1<v.2) e
      change (z.val.2 < z.val.1) = (pair.val.1 < pair.val.2) at bad
      exact (zlt.not_gt (bad.mpr plt)).elim
    · exact fun hh => (zlt.ne hh.2.symm).elim
  · exact Prod.swap_injective.eq_iff.trans Subtype.val_inj

/-- The actual two possible strict emitter roles, with no vertices on a diagonal row. -/
noncomputable def orderedRow (axis : Fin (n+1)) (blocks : ℕ) (lo hi : Fin d) : List (Packet n d blocks × Vertex (n+1)) :=
  if h : lo<hi then row axis ⟨(lo,hi),h⟩ false blocks
  else if h : hi<lo then row axis ⟨(hi,lo),h⟩ true blocks else []

/-- Each emitted vertex has precisely this ordered pair of grouping symbols. -/
theorem mem_orderedRow (axis : Fin (n+1)) (blocks : ℕ) (lo hi : Fin d)
    (pv : Packet n d blocks × Vertex (n+1)) :
    pv ∈ orderedRow axis blocks lo hi ↔ key axis pv = (lo,hi) := by
  rcases lt_trichotomy lo hi with less | rfl | greater
  · rw [orderedRow,dite_eq_left less,mem_row]
    exact (key_pair axis ⟨(lo,hi),less⟩ false pv).symm
  · simp only [orderedRow,lt_self_iff_false,dite_false,List.not_mem_nil,false_iff]
    intro h
    have diff : (key axis pv).1 ≠ (key axis pv).2 := by
      unfold key; split
      · exact (pv.1.1.1 axis).property.ne.symm
      · exact (pv.1.1.1 axis).property.ne
    exact diff ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
  · rw [orderedRow,dite_eq_right greater.not_gt,dite_eq_left greater,mem_row]
    exact (key_pair axis ⟨(hi,lo),greater⟩ true pv).symm

private theorem ordered_nodup (axis : Fin (n+1)) (blocks : ℕ) (lo hi : Fin d) :
    (orderedRow axis blocks lo hi).Nodup := by unfold orderedRow; split <;> first | exact row_nodup .. | (split <;> first | exact row_nodup .. | exact List.nodup_nil)

end FiniteEvaluator.CubeVisits

end BorderVNP
end Computability
end OAI
end
