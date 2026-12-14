-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0282x1b
import OAI.Fused.B0222
import OAI.Fused.B0208
import OAI.Fused.B0239
import OAI.Fused.B0254

-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyPacketLookupLoop
section
/-! # Exact native execution over the selected packet vertices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacket

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM
open private refs_congr from OAI.Computability.BorderVNP.DiagonalTallyMaterializeLoop

variable {w : ℕ}

/-- Bounds for the packet descriptor, every referenced bit, and the selected ID table word. -/
def supplied (m : Memory w) (table limit : ℕ) : ℕ → List Request → Prop
  | _, [] => True
  | p, r::rs => p+2 ≤ limit ∧ r.start+r.digits.length ≤ limit ∧
    (∀ d ∈ r.digits, d.1 < limit) ∧ table+r.index < limit ∧ r.resident m p ∧
    supplied m table limit (p+2) rs

private theorem supplied_congr (m m' : Memory w) (table limit p : ℕ) (rs : List Request)
    (he : ∀ i < limit, m' i = m i) (h : supplied m table limit p rs) : supplied m' table limit p rs := by
  induction rs generalizing p with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨hp,hd,href,ht,⟨a,b,c⟩,tail⟩ := h
    exact ⟨hp,hd,href,ht,⟨(congrArg Fin.val (he p (by omega))).trans a,
      (congrArg Fin.val (he _ (by omega))).trans b,refs_congr m m' _ _ _ he c hd href⟩,
      ih _ tail⟩

/-- Successive selected ID words in the actual output array. -/
def selectedWords (m : Memory w) : ℕ → List (Word w) → Memory w
  | _, [] => m
  | d, x::xs => selectedWords (Function.update m d x) (d+1) xs

theorem selectedWords_before (m : Memory w) (d a : ℕ) (xs : List (Word w)) (ha : a<d) :
    selectedWords m d xs a = m a := by
  induction xs generalizing m d with
  | nil => rfl
  | cons x xs ih =>
    rw [selectedWords,ih _ _ (by omega),Function.update_of_ne ha.ne]

/-- Exact one-word output per owned vertex. -/
theorem selectedWords_at (m : Memory w) (d : ℕ) (xs : List (Word w))
    (i : ℕ) (hi : i<xs.length) : selectedWords m d xs (d+i) = xs[i] := by
  induction xs generalizing m d i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [selectedWords,selectedWords_before _ (d+1) d _ (by omega)]
    | succ i =>
      rw [selectedWords,show d+(i+1) = (d+1)+i by omega,ih _ _ _ (by simpa using hi)]
      rfl

private theorem loop_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (rs : List Request) (p stop dst table limit : ℕ) (hs : ready s p stop dst table)
    (hr : supplied m table limit p rs) (hsep : limit ≤ dst) (hend : p+2*rs.length = stop)
    (hroom : dst+rs.length < 2^w) :
    ∃ es t, Runs pub mac loop s m es t (selectedWords m dst (rs.map fun r => m (table+r.index))) ∧
      traceCost es ≤ 11*rs.length+8*(rs.map fun r => r.digits.length).sum+1 ∧
      ready t stop stop (dst+rs.length) table := by
  induction rs generalizing s m p dst with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at hend
    refine ⟨_,s,.whileDone (by change ¬(s 40).val < (s 41).val; rw [hs.1,hs.2.1,hend]; omega),?_,?_⟩
    · simp [traceCost,VPVNP.RAMBuckets.cost,tick,TeamTranscript.Action.extra]
    · simpa [hend] using hs
  | cons r rs ih =>
    obtain ⟨_,_,_,hTable,resident,tail⟩ := hr
    have hstop : stop < 2^w := hs.2.1 ▸ (s 41).isLt
    simp only [List.length_cons,Nat.mul_succ] at hend hroom
    obtain ⟨a,t,ra,ha,ht⟩ := body_runs pub mac s m r p stop dst table hs resident (by omega)
      (by omega) (by omega)
    let mt := Function.update m dst (m (table+r.index))
    have preserve (i : ℕ) (hi : i<limit) : mt i = m i := Function.update_of_ne (by omega) ..
    have hr' := supplied_congr m mt table limit (p+2) rs preserve tail
    obtain ⟨b,z,rb,hb,hz⟩ := ih t mt (p+2) (dst+1) ht hr' (by omega) (by omega) (by omega)
    have stable : (rs.map fun q => mt (table+q.index)) = rs.map fun q => m (table+q.index) := by
      apply List.map_congr_left
      intro q hq
      have loc (rs : List Request) (ptr : ℕ) (hr : supplied m table limit ptr rs)
          (hq : q ∈ rs) : table+q.index < limit := by
        induction rs generalizing ptr with
        | nil => simp at hq
        | cons z zs ih =>
          rcases List.mem_cons.mp hq with rfl | hm
          · exact hr.2.2.2.1
          · exact ih _ hr.2.2.2.2.2 hm
      exact preserve _ (loc rs (p+2) tail hq)
    rw [stable] at rb
    refine ⟨_,z,.whileStep (by change (s 40).val < (s 41).val; rw [hs.1,hs.2.1]; omega) ra rb,?_,?_⟩
    · change 1+traceCost (a++b) ≤ _
      rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,Nat.mul_add]
      omega
    · simpa only [List.length_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hz

/-- The four directory words accessed by the fixed packet table routine. -/
def frameAt (pub : Arg → Word w) (m : Memory w) (p dst table n : ℕ) : Prop :=
  (m ((pub 0).val+45)).val = p ∧ (m ((pub 0).val+46)).val = n ∧
    (m ((pub 0).val+47)).val = table ∧ (m ((pub 0).val+71)).val = dst

/-- Run the compiled table on the actual list of owned packet vertices, producing
exactly the IDs retrieved from the finite table. The loop's digits come only from the
referenced selector, vertex, shared demand and supply banks and the two literal words. -/
theorem packetLookup_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (rs : List Request) (p dst table limit : ℕ)
    (hf : frameAt pub m p dst table rs.length) (hs : supplied m table limit p rs)
    (hsep : limit ≤ dst) (hdir : (pub 0).val+71 < 2^w)
    (hptr : p+2*rs.length < 2^w) (hout : dst+rs.length < 2^w) :
    ∃ es t, Runs pub mac packetLookup s m es t (selectedWords m dst (rs.map fun r => m (table+r.index))) ∧
      traceCost es ≤ setup.slots+11*rs.length+8*(rs.map fun r => r.digits.length).sum+1 ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) := by
  obtain ⟨hp,hn,hTab,hd⟩ := hf
  have hw : w ≠ 0 := by rintro rfl; simp at hdir
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [setup,readFrame,Code.block,Code.evalNat,Code.safeReadOnly,readings,Function.update,addressOp,
      addressOpFits,hp,hn,hw]; omega
  obtain ⟨a,t,ra,ha,ht⟩ := Code.runReadOnly setup pub mac m s safe
  have loaded : ready t p (p+2*rs.length) dst table := by
    change readings t 40 = _ ∧ readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 43 = _ ∧ readings t 63 = _
    rw [ht]
    simp [setup,readFrame,Code.block,Code.evalNat,readings,Function.update,addressOp,hp,hd,hTab,hn,two_mul]
  obtain ⟨b,z,rb,hb,_⟩ := loop_runs pub mac t m rs p _ dst table limit loaded hs hsep rfl hout
  have run := ra.seq rb
  refine ⟨_,_,run,?_,DiagonalTallyRAM.ordinary_run (show DiagonalTallyRAM.ordinary packetLookup = true by decide) run⟩
  rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]; omega

end DiagonalTallyPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyPacketEmit
section
/-!
# Emitting physical packet lookup operands from the owned triples

The ownership scan emits triples (packet base, selector number, vertex number). The first
native loop writes a begin/end pair for each row. The second resolves each digit's
fixed recipe into a literal word address or a relative packet address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA

/-- The frame fields for the generated operand vectors. -/
structure Frame where
  /-- The number of owned packet vertices. -/
  count : ℕ
  /-- First input triple. -/
  triples : ℕ
  /-- Start of fixed relative recipes indexed by selector, vertex and digit. -/
  recipes : ℕ
  /-- First generated absolute bit reference. -/
  refs : ℕ
  /-- First generated row descriptor. -/
  descriptors : ℕ
  /-- Word holding literal zero. -/
  zeroAddr : ℕ
  /-- Word holding literal one. -/
  oneAddr : ℕ
  /-- Digits in every fixed lookup argument. -/
  width : ℕ
  /-- Cardinality of the cube vertex alphabet. -/
  vertices : ℕ

/-- Initial values of the native frame fields. -/
def Frame.resident (f : Frame) (pub : Arg → ℕ) (m : ℕ → ℕ) : Prop :=
  let a := pub 0
  m (a+46) = f.count ∧ m (a+78) = f.triples ∧ m (a+79) = f.recipes ∧
    m (a+80) = f.refs ∧ m (a+45) = f.descriptors ∧ m (a+81) = f.zeroAddr ∧
    m (a+82) = f.oneAddr ∧ m (a+83) = f.width ∧ m (a+84) = f.vertices

/-- Shared row-major recipe location for the selected cube vertex and digit. -/
def Frame.recipeAddr (f : Frame) (m : ℕ → ℕ) (i j : ℕ) : ℕ :=
  f.recipes+(m (f.triples+3*i+1)*f.vertices+m (f.triples+3*i+2))*f.width+j

/-- Address represented by one code from the fixed finite recipe table. -/
def Frame.resolve (f : Frame) (base code : ℕ) : ℕ :=
  if code=0 then f.zeroAddr else if code=1 then f.oneAddr else base+(code-2)

/-- Result of the absolute-address computation for one flattened reference. -/
def Frame.refValue (f : Frame) (m : ℕ → ℕ) (k : ℕ) : ℕ :=
  f.resolve (m (f.triples+3*(k/f.width))) (m (f.recipeAddr m (k/f.width) (k%f.width)))

/-- Word of the flattened begin/end descriptor array. -/
def Frame.descValue (f : Frame) (k : ℕ) : ℕ := f.refs+(k/2+k%2)*f.width

/-- A prefix of an output array as an actual memory update. -/
def written (dst : ℕ) (output : ℕ → ℕ) (m : ℕ → ℕ) (n a : ℕ) : ℕ :=
  if dst ≤ a ∧ a-dst<n then output (a-dst) else m a

theorem written_at (dst : ℕ) (output m : ℕ → ℕ) {n i : ℕ} (hi : i<n) :
    written dst output m n (dst+i) = output i := by simp [written,hi]

theorem written_before (dst : ℕ) (output m : ℕ → ℕ) {n i : ℕ} (hi : i<dst) :
    written dst output m n i = m i := by simp [written,Nat.not_le_of_lt hi]

/-- The next word write extends the physical prefix by one. -/
theorem written_step (dst : ℕ) (out m : ℕ → ℕ) (i : ℕ) :
    Function.update (written dst out m i) (dst+i) (out i) = written dst out m (i+1) := by
  funext a
  by_cases he : a=dst+i
  · subst a; simp [written]
  · rw [Function.update_of_ne he]
    unfold written; split_ifs <;> first | rfl | omega

/-- Read the native directory and prepare both flattened loop bounds. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,
  readFrame 4 62 63 46,readFrame 5 62 63 78,readFrame 6 62 63 79,readFrame 7 62 63 80,
  readFrame 8 62 63 45,readFrame 9 62 63 81,readFrame 10 62 63 82,readFrame 11 62 63 83,
  readFrame 12 62 63 84,.binary .add 13 4 4,.binary .mul 14 4 11,.copy 15 0]

/-- One half of a row descriptor: use the row number and side to compute its begin or end. -/
def descStep : Code := .block [
  .binary .div 16 15 2,.binary .mod 17 15 2,.binary .add 16 16 17,.binary .mul 16 16 11,
  .binary .add 16 7 16,.binary .add 17 8 15,.store 17 16,.binary .add 15 15 1]

/-- Use the flattened reference index to locate its triple and selected recipe slot. -/
def selectRef : Code := .block [
  .binary .div 16 15 11,.binary .mod 17 15 11,.binary .mul 16 3 16,.binary .add 16 5 16,
  .load 18 16,.binary .add 16 16 1,.load 19 16,.binary .add 16 16 1,.load 20 16,
  .binary .mul 19 19 12,.binary .add 19 19 20,.binary .mul 19 19 11,
  .binary .add 19 6 19,.binary .add 19 19 17,.load 21 19]

/-- Relocate a literal or relative packet address according to the static recipe. -/
def resolveRef : Code := .ifEq 21 0 (.copy 22 9) (.ifEq 21 1 (.copy 22 10)
  (.seq (.binary .sub 22 21 2) (.binary .add 22 18 22)))

/-- Store the computed absolute address and advance the flattened reference cursor. -/
def storeRef : Code := .block [.binary .add 23 7 15,.store 23 22,.binary .add 15 15 1]

/-- Compute and write the next actual packet argument source. -/
def refStep : Code := .seq selectRef (.seq resolveRef storeRef)

/-- Produce all reference operands from the triples, before reading the selected IDs. -/
def emitReferences : Code := .block [setup,.whileLt 15 13 descStep,.copy 15 0,.whileLt 15 14 refStep]

/-- The immutable source tables precede both outputs, and all reached addresses fit
the actual word space. The directory's fixed recipe contents can be shared among all teams. -/
structure Frame.Fits (f : Frame) (m : ℕ → ℕ) (w frame : ℕ) : Prop where
  /-- Full runtime frame is below the fresh arrays. -/
  frameBefore : frame+85 ≤ f.descriptors
  /-- The triple stream is below the generated descriptors. -/
  triplesBefore : f.triples+3*f.count ≤ f.descriptors
  /-- Every needed fixed recipe entry is below the generated descriptors. -/
  recipesBefore : ∀ i < f.count, ∀ j < f.width, f.recipeAddr m i j < f.descriptors
  /-- The two distinct output arrays are in increasing order. -/
  outputs : f.descriptors+2*f.count ≤ f.refs
  /-- The final output sentinel fits. -/
  room : f.refs+f.count*f.width < 2^w
  /-- Packet-relative physical bit addresses fit, including those from delivered triples. -/
  digit : ∀ k < f.count*f.width, f.refValue m k < 2^w
  /-- Every selected slice number fits, including when the cube table has no lookup digits. -/
  slice : ∀ i < f.count, m (f.triples+3*i+1)*f.vertices+m (f.triples+3*i+2) < 2^w

/-- Loop registers shared by the two consecutive table writers. -/
structure State (f : Frame) (i : ℕ) (z : NatState) : Prop where
  zeroEq : z.reg 0 = 0
  oneEq : z.reg 1 = 1
  twoEq : z.reg 2 = 2
  threeEq : z.reg 3 = 3
  count : z.reg 4 = f.count
  triples : z.reg 5 = f.triples
  recipes : z.reg 6 = f.recipes
  refs : z.reg 7 = f.refs
  descriptors : z.reg 8 = f.descriptors
  zeroAddr : z.reg 9 = f.zeroAddr
  oneAddr : z.reg 10 = f.oneAddr
  width : z.reg 11 = f.width
  vertices : z.reg 12 = f.vertices
  numDesc : z.reg 13 = 2*f.count
  numRefs : z.reg 14 = f.count*f.width
  cursor : z.reg 15 = i

/-- Equality of the protected frame registers suffices to retain the whole loop state. -/
theorem State.preserve {f : Frame} {i j : ℕ} {z z' : NatState} (hs : State f i z)
    (h : ∀ r : Reg, r.val < 15 → z'.reg r = z.reg r) (hj : z'.reg 15 = j) : State f j z' := by
  constructor
  all_goals first | exact hj | rw [h _ (by decide)]; first
    | exact hs.zeroEq | exact hs.oneEq | exact hs.twoEq | exact hs.threeEq | exact hs.count
    | exact hs.triples | exact hs.recipes | exact hs.refs | exact hs.descriptors
    | exact hs.zeroAddr | exact hs.oneAddr | exact hs.width | exact hs.vertices
    | exact hs.numDesc | exact hs.numRefs

/-- One descriptor step reaches the exact new prefix. -/
theorem descStep_runs {w : ℕ} (f : Frame) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (orig : ℕ → ℕ) (i : ℕ) (hi : i<2*f.count)
    (fit : f.Fits orig w (pub 0).val) (state : State f i (.ofWords s m))
    (mem : readings m = written f.descriptors f.descValue orig i) :
    BoundedRun pub mac descStep s m descStep.slots (fun z => State f (i+1) z ∧
      z.mem = written f.descriptors f.descValue orig (i+1)) := by
  let z := NatState.ofWords s m
  change State f i z at state
  have initial := state
  obtain ⟨_,h1,h2,_,_,_,_,h7,h8,_,_,h11,_,_,_,h15⟩ := state
  have divBound : i/2+i%2 ≤ f.count := by omega
  have hd := Nat.mul_le_mul_right f.width divBound
  have hw := fit.room
  have hout := fit.outputs
  have safe : descStep.fixedSafe w (readings pub) z := by
    simp [descStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,h1,h2,h7,h8,h11,h15]; omega
  apply (descStep.runFixed pub mac s m safe).mono le_rfl
  intro z' eq
  rw [eq]
  change State f (i+1) (descStep.fixedEval (readings pub) z) ∧
    (descStep.fixedEval (readings pub) z).mem = _
  constructor
  · apply State.preserve (i := i) (z := z) (by assumption)
    · exact Code.fixedEval_protected _ _ _ (show descStep.protects 15 = true by decide)
    · simp [descStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,h15,h1]
  · change z.mem = written f.descriptors f.descValue orig i at mem
    simp [descStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,h2,h7,h8,h11,h15]
    rw [mem]
    exact written_step _ _ _ _

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyPacketEmitRef
section
/-! # Native computation of each packet-relative address -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA

variable {w : ℕ}

private theorem read_preserves_state (c : Code) (pub : Arg → Word w) (m : Memory w)
    (s t : Bank w) (f : Frame) (i : ℕ) (state : State f i (.ofWords s m))
    (hc : c.protects 16 = true) (he : readings t = c.evalNat (readings pub) (readings m) (readings s)) :
    State f i (.ofWords t m) := by
  have hr (r : Reg) (h : r.val<16) : readings t r = readings s r := by
    rw [he,c.evalNat_protected _ _ _ hc r h]
  apply state.preserve (fun r h => hr r (by omega))
  exact (hr 15 (by decide)).trans state.cursor

private theorem select_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (orig : ℕ → ℕ) (i : ℕ) (hi : i<f.count*f.width)
    (fit : f.Fits orig w (pub 0).val) (state : State f i (.ofWords s m))
    (unchanged : ∀ a < f.descriptors, readings m a = orig a) :
    ∃ es t, Runs pub mac selectRef s m es t m ∧ traceCost es ≤ selectRef.slots ∧
      State f i (.ofWords t m) ∧ readings t 18 = orig (f.triples+3*(i/f.width)) ∧
      readings t 21 = orig (f.recipeAddr orig (i/f.width) (i%f.width)) := by
  have initial := state
  obtain ⟨_,h1,_,h3,_,h5,h6,_,_,_,_,h11,h12,_,_,h15⟩ := state
  change readings s 1 = _ at h1
  change readings s 3 = _ at h3
  change readings s 5 = _ at h5
  change readings s 6 = _ at h6
  change readings s 11 = _ at h11
  change readings s 12 = _ at h12
  change readings s 15 = _ at h15
  have hw : 0<f.width := by by_contra! h; rw [show f.width=0 by omega,Nat.mul_zero] at hi; omega
  have hrow : i/f.width<f.count := (Nat.div_lt_iff_lt_mul hw).mpr hi
  have hdigit := Nat.mod_lt i hw
  have htr := fit.triplesBefore
  have hdir := fit.outputs
  have hroom := fit.room
  have hBase := unchanged (f.triples+3*(i/f.width)) (by omega)
  have hSel := unchanged (f.triples+3*(i/f.width)+1) (by omega)
  have hVert := unchanged (f.triples+3*(i/f.width)+2) (by omega)
  have hRecipe := fit.recipesBefore (i/f.width) hrow (i%f.width) hdigit
  have hCode := unchanged _ hRecipe
  have hSlice := fit.slice (i/f.width) hrow
  unfold Frame.recipeAddr at hRecipe hCode
  have safe : selectRef.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [selectRef,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOp,addressOpFits,
      h1,h3,h5,h6,h11,h12,h15,hSel,hVert,hw]
    omega
  obtain ⟨es,t,r,hc,ht⟩ := Code.runReadOnly selectRef pub mac m s safe
  refine ⟨es,t,r,hc,read_preserves_state selectRef pub m s t f i initial (by decide) ht,?_⟩
  rw [ht]
  simp [selectRef,Code.block,Code.evalNat,Function.update,addressOp,h1,h3,h5,h6,h11,h12,h15,
    hBase,hSel,hVert,hCode,Frame.recipeAddr]

private theorem resolve_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (i base code : ℕ) (state : State f i (.ofWords s m))
    (h18 : readings s 18 = base) (h21 : readings s 21 = code)
    (hfit : f.resolve base code < 2^w) :
    ∃ es t, Runs pub mac resolveRef s m es t m ∧ traceCost es ≤ resolveRef.slots ∧
      State f i (.ofWords t m) ∧ readings t 22 = f.resolve base code := by
  have h0 : readings s 0 = 0 := state.zeroEq
  have h1 : readings s 1 = 1 := state.oneEq
  have h2 : readings s 2 = 2 := state.twoEq
  have h9 : readings s 9 = f.zeroAddr := state.zeroAddr
  have h10 : readings s 10 = f.oneAddr := state.oneAddr
  have spec : resolveRef.safeReadOnly w (readings pub) (readings m) (readings s) ∧
      resolveRef.evalNat (readings pub) (readings m) (readings s) 22 = f.resolve base code := by
    by_cases hz : code=0 <;> by_cases ho : code=1 <;>
      simp_all [resolveRef,Code.safeReadOnly,Code.evalNat,Frame.resolve,Function.update,addressOpFits,addressOp]
    omega
  obtain ⟨es,t,r,hc,ht⟩ := Code.runReadOnly resolveRef pub mac m s spec.1
  exact ⟨es,t,r,hc,read_preserves_state resolveRef pub m s t f i state (by decide) ht,
    (congrFun ht 22).trans spec.2⟩

/-- Fetch and relocate the current digit's reference, and write that word into the
generated vector. The earlier prefix and each protected register survive. -/
theorem refStep_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (orig previous : ℕ → ℕ) (i : ℕ) (hi : i<f.count*f.width)
    (fit : f.Fits orig w (pub 0).val) (state : State f i (.ofWords s m))
    (unchanged : ∀ a < f.descriptors, readings m a = orig a)
    (mem : readings m = written f.refs (f.refValue orig) previous i) :
    BoundedRun pub mac refStep s m refStep.slots (fun z => State f (i+1) z ∧
      z.mem = written f.refs (f.refValue orig) previous (i+1)) := by
  obtain ⟨a,t,ra,ha,ht,t18,t21⟩ := select_runs pub mac s m f orig i hi fit state unchanged
  obtain ⟨b,u,rb,hb,hu,u22⟩ := resolve_runs pub mac t m f i _ _ ht t18 t21 (fit.digit i hi)
  change readings u 22 = f.refValue orig i at u22
  let z := NatState.ofWords u m
  change State f i z at hu
  have h1 := hu.oneEq
  have h7 := hu.refs
  have h15 := hu.cursor
  change z.reg 22 = _ at u22
  have room := fit.room
  have safe : storeRef.fixedSafe w (readings pub) z := by
    simp [storeRef,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,Function.update,
      addressOp,addressOpFits,h7,h15,h1]; omega
  obtain ⟨c,y,my,rc,hc,eq⟩ := storeRef.runFixed pub mac u m safe
  refine ⟨_,y,my,ra.seq (rb.seq rc),?_,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost c) ≤ selectRef.slots+(resolveRef.slots+storeRef.slots)
    omega
  · rw [eq]
    change State f (i+1) (storeRef.fixedEval (readings pub) z) ∧
      (storeRef.fixedEval (readings pub) z).mem = _
    constructor
    · apply hu.preserve (Code.fixedEval_protected _ _ _ (show storeRef.protects 15 = true by decide))
      simp [storeRef,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,h15,h1]
    · change z.mem = written f.refs (f.refValue orig) previous i at mem
      simp [storeRef,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,h7,h15,u22]
      rw [mem,written_step]

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyOperandArray
section
/-! # Native array stores for the count and use operand directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit

/-- Store the computed value at the next physical array index and advance. -/
def save : Code := .block [.binary .add 54 42 40,.store 54 50,.binary .add 40 40 43]

/-- Each expression reads the physical row index in register 40 and returns register 50. -/
def array (expr : Code) : Code := .whileLt 40 41 (.seq expr save)

private structure State (orig : Reg → ℕ) (mem : ℕ → ℕ) (output : ℕ → ℕ)
    (dst len i : ℕ) (z : NatState) : Prop where
  low : ∀ j : Reg, j.val<40 → z.reg j=orig j
  cursor : z.reg 40=i
  bound : z.reg 41=len
  dest : z.reg 42=dst
  unit : z.reg 43=1
  image : z.mem=written dst output mem i

/-- Every initialized array entry is written by an actual native store. The original
state is otherwise unrestricted, including old contents of the destination interval. -/
theorem array_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (expr : Code) (output : ℕ → ℕ) (dst len : ℕ)
    (hp : expr.protects 44=true) (h0 : (s 40).val=0) (hn : (s 41).val=len)
    (hd : (s 42).val=dst) (hu : (s 43).val=1) (hroom : dst+len<2^w)
    (value : ∀ (i : ℕ), i<len → ∀ z : NatState,
      (∀ j : Reg, j.val<40 → z.reg j=(s j).val) → z.reg 40=i → z.reg 43=1 →
      expr.safeReadOnly w (readings pub) z.mem z.reg ∧
        expr.evalNat (readings pub) z.mem z.reg 50=output i) :
    ∃ es t mt, Runs pub mac (array expr) s m es t mt ∧
      traceCost es ≤ len*(expr.slots+save.slots+1)+1 ∧
      readings mt=written dst output (readings m) len ∧
      (∀ j : Reg, j.val<40 → t j=s j) := by
  let P := State (readings s) (readings m) output dst len
  have step (i : ℕ) (hi : i<len) (u : Bank w) (mu : Memory w) (hs : P i (.ofWords u mu)) :
      BoundedRun pub mac (.seq expr save) u mu (expr.slots+save.slots) (P (i+1)) := by
    let z := NatState.ofWords u mu
    change P i z at hs
    obtain ⟨lo,ci,bn,de,un,mi⟩ := hs
    obtain ⟨safe,val⟩ := value i hi z lo ci un
    obtain ⟨a,u₁,r₁,c₁,e₁⟩ := expr.runReadOnly pub mac mu u safe
    let z₁ := NatState.ofWords u₁ mu
    have stable (j : Reg) (hj : j.val<44) : z₁.reg j=z.reg j :=
      (congrFun e₁ j).trans (expr.evalNat_protected _ _ _ hp _ hj)
    have ci₁ := (stable 40 (by decide)).trans ci
    have bn₁ := (stable 41 (by decide)).trans bn
    have de₁ := (stable 42 (by decide)).trans de
    have un₁ := (stable 43 (by decide)).trans un
    have val₁ : z₁.reg 50=output i := (congrFun e₁ 50).trans val
    have safe₁ : save.fixedSafe w (readings pub) z₁ := by
      simp [save,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
        Function.update,addressOpFits,ci₁,de₁,un₁]; omega
    obtain ⟨b,y,my,r₂,c₂,e₂⟩ := save.runFixed pub mac u₁ mu safe₁
    refine ⟨_,y,my,r₁.seq r₂,?_,?_⟩
    · rw [show traceCost (a++b)=traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]; omega
    · rw [e₂]
      change P (i+1) (save.fixedEval (readings pub) z₁)
      constructor
      case low =>
        intro j hj
        have h40 : j≠40 := by rintro rfl; exact (by decide : ¬ (40 : Reg).val<40) hj
        have h54 : j≠54 := by rintro rfl; exact (by decide : ¬ (54 : Reg).val<40) hj
        simpa [save,Code.block,Code.fixedEval,Code.evalNat,Function.update,h40,h54] using
          (stable j (by omega)).trans (lo j hj)
      case image =>
        have mem₁ : z₁.mem=written dst output (readings m) i := mi
        simp [save,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,ci₁,de₁,val₁,
          mem₁,written_step]
      all_goals simp [save,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,ci₁,bn₁,de₁,un₁]
  have init : P 0 (.ofWords s m) := ⟨fun _ _ => rfl,h0,hn,hd,hu,by funext j; simp [written,NatState.ofWords]⟩
  obtain ⟨es,t,mt,r,hcost,endState⟩ := run_counted_loop pub mac 40 41 (.seq expr save)
    len (expr.slots+save.slots) P (fun _ _ h => ⟨h.cursor,h.bound⟩) step 0 (by omega) s m init
  exact ⟨es,t,mt,r,by simpa using hcost,endState.image,fun j hj => Fin.ext (endState.low j hj)⟩

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyOperandExpressions
section
/-! # Native descriptor and bit-reference expressions for compact cell reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM RoutingISA

/-- A fixed gadget-count field or all copies of the marked unary rows in one bottom bundle. -/
inductive Kind | count | unary deriving DecidableEq

/-- Registers kept live while a count block or one decoded bundle is being emitted. -/
structure Frame where
  /-- Number of parameter coordinates. -/
  parameters : ℕ
  /-- Number of fixed gadget coordinates. -/
  gadgets : ℕ
  /-- Number of bits per gadget count. -/
  width : ℕ
  /-- Address of a zero word in ordinary memory. -/
  zeroAddr : ℕ
  /-- Start of the packed sidecar including its count. -/
  side : ℕ
  /-- Number of marked positions in that original site. -/
  marked : ℕ
  /-- Number of copies in the current bundle. -/
  copies : ℕ
  /-- Absolute first report-bit address for this stage. -/
  external : ℕ
  /-- First output descriptor word. -/
  descriptors : ℕ
  /-- First output reference word. -/
  refs : ℕ
  /-- Previously emitted operand count. -/
  prior : ℕ

/-- Values of the stable caller registers. -/
structure Frame.Loaded (f : Frame) (r : Reg → ℕ) : Prop where
  /-- Parameter-coordinate offset. -/
  parameters : r 9=f.parameters
  /-- Fixed gadget count. -/
  gadgets : r 10=f.gadgets
  /-- Bit width of each gadget count. -/
  width : r 11=f.width
  /-- Physical zero-word address. -/
  zeroAddr : r 12=f.zeroAddr
  /-- Decoded metadata base. -/
  side : r 20=f.side
  /-- Current bundle multiplicity. -/
  copies : r 21=f.copies
  /-- Current absolute report cursor. -/
  external : r 22=f.external
  /-- Current five-word descriptor cursor. -/
  descriptors : r 30=f.descriptors
  /-- Current reference cursor. -/
  refs : r 31=f.refs
  /-- Number of previously appended operands. -/
  prior : r 32=f.prior

/-- Each selected unary copy has one reference; each count has a full bit field. -/
def Frame.nrefs (f : Frame) : Kind → ℕ
  | .count => f.gadgets*f.width
  | .unary => f.marked*f.copies

/-- Number of five-word descriptors actually appended. -/
def Frame.nrows (f : Frame) : Kind → ℕ
  | .count => f.gadgets
  | .unary => f.marked*f.copies

/-- Sufficient physical word headroom for this block's dynamic cursors and indirect addresses. -/
structure Frame.Fits (f : Frame) (k : Kind) (w : ℕ) : Prop where
  /-- The small immediate five fits. -/
  small : 5<2^w
  /-- Last decoded triple and its end sentinel fit. -/
  sideEnd : f.side+1+3*f.marked<2^w
  /-- The entire external report interval fits. -/
  externalEnd : f.external+f.nrefs k<2^w
  /-- The reference array fits. -/
  refsEnd : f.refs+f.nrefs k<2^w
  /-- The descriptor array fits. -/
  descEnd : f.descriptors+5*f.nrows k<2^w
  /-- All gadget coordinates fit. -/
  coordinateEnd : f.parameters+f.gadgets<2^w
  /-- The final operand count fits. -/
  countEnd : f.prior+f.nrows k<2^w

/-- Word at the given index of the bit-reference vector. Count bits are physically
little-endian and are enumerated most-significant first by the gather operation. -/
def Frame.refValue (f : Frame) (k : Kind) (i : ℕ) : ℕ :=
  match k with
  | .unary => f.external+i
  | .count => f.external+(i-i%f.width+(f.width-1-i%f.width))

/-- The five ordinary descriptor fields at the given flattened index. -/
def Frame.field (f : Frame) (k : Kind) (i : ℕ) : ℕ :=
  let g := i/5
  let j := i%5
  match k with
  | .unary =>
    let p := f.side+3*(g/f.copies)+1
    if j=0 then 0 else if j=1 then p else if j=2 then f.refs+g
    else if j=3 then f.refs+g+1 else p+1
  | .count =>
    let a := f.refs+g*f.width
    if j=0 then f.parameters+g else if j=1 then f.zeroAddr else if j=2 then a
    else if j=3 then a+f.width else f.zeroAddr

/-- Compile one bit-reference expression, using the actual physical index and live cursors. -/
def refExpr : Kind → Code
  | .unary => .binary .add 50 22 40
  | .count => .block [.binary .mod 44 40 11,.binary .sub 45 40 44,.binary .sub 46 11 43,
      .binary .sub 46 46 44,.binary .add 45 45 46,.binary .add 50 22 45]

/-- Decode the flattened field index once, then read the relevant static or dynamic operands. -/
def fieldExpr (k : Kind) : Code :=
  let index := Code.block [.constant 46 5,.binary .div 44 40 46,.binary .mod 45 40 46,
    .constant 47 0,.constant 48 2,.constant 49 3]
  let assign (a b c d e : Code) := Code.ifEq 45 47 a
    (.ifEq 45 43 b (.ifEq 45 48 c (.ifEq 45 49 d e)))
  .seq index (match k with
  | .unary => .block [.binary .div 51 44 21,.binary .mul 51 49 51,.binary .add 51 20 51,
      .binary .add 51 51 43,.binary .add 52 31 44,
      assign (.copy 50 47) (.copy 50 51) (.copy 50 52) (.binary .add 50 52 43) (.binary .add 50 51 43)]
  | .count => .block [.binary .mul 51 44 11,.binary .add 52 31 51,
      assign (.binary .add 50 9 44) (.copy 50 12) (.copy 50 52) (.binary .add 50 52 11) (.copy 50 12)])

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyPacketEmitRun
section
/-! # Returning native execution for all owned packet argument references -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA

variable {w : ℕ}

/-- Memory after the complete descriptor and reference arrays have been written. -/
def Frame.image (f : Frame) (orig : ℕ → ℕ) : ℕ → ℕ :=
  written f.refs (f.refValue orig) (written f.descriptors f.descValue orig (2*f.count)) (f.count*f.width)

/-- Physical addresses preceding both output arrays retain their original values. -/
theorem Frame.image_before (f : Frame) (m : ℕ → ℕ) (hd : f.descriptors ≤ f.refs) (a : ℕ)
    (h : a < f.descriptors) : f.image m a = m a := by
  rw [Frame.image,written_before _ _ _ (h.trans_le hd),written_before _ _ _ h]

/-- An entire generated digit-address vector is in the bank starting at slot 80. -/
theorem Frame.image_ref (f : Frame) (m : ℕ → ℕ) (i : ℕ) (hi : i < f.count*f.width) :
    f.image m (f.refs+i) = f.refValue m i := written_at _ _ _ hi

/-- The end pointers and start pointers for all vertices are in the descriptor bank. -/
theorem Frame.image_descriptor (f : Frame) (m : ℕ → ℕ) (h : f.descriptors+2*f.count ≤ f.refs)
    (i : ℕ) (hi : i<2*f.count) : f.image m (f.descriptors+i) = f.descValue i := by
  rw [Frame.image,written_before _ _ _ (by omega),written_at _ _ _ hi]

set_option maxRecDepth 4000 in
private theorem setup_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : Frame) (hr : f.resident (readings pub) (readings m))
    (fit : f.Fits (readings m) w (pub 0).val) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧ State f 0 (.ofWords t m) := by
  obtain ⟨count,triples,recipes,refs,desc,zeroAddr,oneAddr,width,vertices⟩ := hr
  have dir : readings pub 0+84 < 2^w := by
    change (pub 0).val+84 < _
    have := fit.frameBefore; have := fit.outputs; have := fit.room; omega
  have space := fit.room
  have hd := fit.outputs
  have hw : w ≠ 0 := by rintro rfl; simp at dir
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,count,width,hw]; omega
  obtain ⟨es,t,r,hc,ht⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,t,r,hc,?_⟩
  constructor
  all_goals
    change readings t _ = _
    rw [ht]
    simp (config := {decide := true}) [setup,readFrame,Code.block,Code.evalNat,Function.update,addressOp,
      count,triples,recipes,refs,desc,zeroAddr,oneAddr,width,vertices,two_mul]

/-- The actual finite native table resolves every owned triple and static recipe.
No dynamic bit-address vector is assumed on entry. -/
theorem emitReferences_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : Frame) (hr : f.resident (readings pub) (readings m))
    (fit : f.Fits (readings m) w (pub 0).val) :
    ∃ es t m', Runs pub mac emitReferences s m es t m' ∧
      traceCost es ≤ setup.slots+(2*f.count)*(descStep.slots+1)+1+1+
        (f.count*f.width)*(refStep.slots+1)+1 ∧
      readings m' = f.image (readings m) ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) := by
  let orig := readings m
  obtain ⟨a,t,ra,ha,ht⟩ := setup_runs pub mac s m f hr fit
  let I (i : ℕ) (z : NatState) := State f i z ∧ z.mem = written f.descriptors f.descValue orig i
  have hI : I 0 (.ofWords t m) := ⟨ht,by funext k; simp [written,orig,NatState.ofWords]⟩
  obtain ⟨b,u,mu,rb,hb,hu⟩ := run_counted_loop pub mac 15 13 descStep (2*f.count) descStep.slots I
    (fun _ _ h => ⟨h.1.cursor,h.1.numDesc⟩)
    (fun i hi su mu h => descStep_runs f pub mac su mu orig i hi fit h.1 h.2) 0 (by omega) t m hI
  let previous := written f.descriptors f.descValue orig (2*f.count)
  have mPrev : readings mu = previous := hu.2
  have hc : (Code.copy 15 0).safeReadOnly w (readings pub) (readings mu) (readings u) := trivial
  obtain ⟨c,y,rc,hc',cy⟩ := (Code.copy 15 0).runReadOnly pub mac mu u hc
  have hReset : State f 0 (.ofWords y mu) := by
    apply hu.1.preserve
    · intro j hj
      change readings y j = readings u j
      rw [cy]
      exact (Code.copy 15 0).evalNat_protected _ _ _ (by decide) j hj
    · change readings y 15 = 0
      rw [cy]; simp only [Code.evalNat,Function.update_self]; exact hu.1.zeroEq
  let J (i : ℕ) (z : NatState) := State f i z ∧ z.mem = written f.refs (f.refValue orig) previous i
  have hJ : J 0 (.ofWords y mu) := ⟨hReset,by funext k; simp [written,NatState.ofWords,mPrev]⟩
  have step (i : ℕ) (hi : i<f.count*f.width) (sy : Bank w) (my : Memory w)
      (h : J i (.ofWords sy my)) :
      BoundedRun pub mac refStep sy my refStep.slots (J (i+1)) := by
    apply refStep_runs pub mac sy my f orig previous i hi fit h.1 _ h.2
    intro k hk
    change (NatState.ofWords sy my).mem k = orig k
    rw [h.2,written_before _ _ _ (by have := fit.outputs; omega)]
    exact written_before _ _ _ hk
  obtain ⟨d,z,mz,rd,hd,hz⟩ := run_counted_loop pub mac 15 14 refStep (f.count*f.width) refStep.slots J
    (fun _ _ h => ⟨h.1.cursor,h.1.numRefs⟩) step 0 (by omega) y mu hJ
  have run : Runs pub mac emitReferences s m (a++(b++(c++d))) z mz := ra.seq (rb.seq (rc.seq rd))
  refine ⟨_,z,mz,run,?_,hz.2,DiagonalTallyRAM.ordinary_run (by decide) run⟩
  unfold traceCost
  simp only [VPVNP.RAMBuckets.cost_append]
  change traceCost a+(traceCost b+(traceCost c+traceCost d)) ≤ _
  simp only [Nat.sub_zero] at hb hd
  change traceCost c ≤ 1 at hc'
  omega

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyPacketEvidence
section
/-! # Interpreting the emitted references at an owned cube vertex -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA Cube Cube.Tally VPVNP.MotifBase DiagonalTallyGather
open DiagonalTallyMaterialize (digitRefsAt)

variable {n b h K s D w : ℕ}

/-- The selected packet term and the physical assignment at one owned vertex.
Only attached ends and incident edges are required by the native execution. -/
structure Visit (n b h K s : ℕ) where
  /-- Runtime address of this packet’s bit bank. -/
  base : ℕ
  /-- Selected cube summand supplied to all incident groups. -/
  selector : Selector n K h
  /-- Cube vertex owned by the current processor group. -/
  vertex : Vertex (n+1)
  /-- Demand-end words of the assigned packet. -/
  ends : Ends n → Fin (h*b) → Bool
  /-- One shared assignment for each directed supply edge. -/
  supply : (e : Edge (n+1)) → Fin (payload (onEdge s) selector.2 e) → Bool

/-- The row of the genuine cube table for this visit. -/
def Visit.entry (v : Visit n b h K s) (D : ℕ) : TableEntry n b h K s :=
  packetEntry D b s v.selector v.vertex v.ends v.supply

/-- The reference vector with its physical addresses and the bits reached in the source bank. -/
noncomputable def Visit.request (v : Visit n b h K s) (f : Frame) (m : ℕ → ℕ) (i : ℕ) :
    DiagonalTallyPacket.Request :=
  ⟨f.refs+i*f.width,(recipe v.selector v.vertex b s).map fun r =>
    let a := r.address v.base f.zeroAddr f.oneAddr
    (a,decide (m a = 1))⟩

/-- The three runtime words written by the physical packet ownership scan. -/
def Visit.tripleAt (v : Visit n b h K s) (m : ℕ → ℕ) (p : ℕ) : Prop :=
  m p=v.base ∧ m (p+1)=(selectorOrder n K h v.selector).val ∧
    m (p+2)=(vertexOrder (n+1) v.vertex).val

/-- A single fixed relative recipe table shared by all packet instances and input lengths. -/
def Frame.recipeAt (f : Frame) (m : ℕ → ℕ) (n b h K s : ℕ) : Prop :=
  f.width = argumentWidth n b h K s ∧ f.vertices = Fintype.card (Vertex (n+1)) ∧
    ∀ (u : Selector n K h) (v : Vertex (n+1)) (j : ℕ) (hj : j<(recipe u v b s).length),
      m (f.recipes+((selectorOrder n K h u).val*f.vertices+(vertexOrder _ v).val)*f.width+j) =
        ((recipe u v b s)[j]).code

private theorem resolve_code (f : Frame) (base : ℕ) (r : Reference) :
    f.resolve base r.code = r.address base f.zeroAddr f.oneAddr := by
  cases r with
  | literal b => cases b <;> rfl
  | packet k =>
    simp [Frame.resolve,Reference.code,Reference.address,show k+2≠1 by omega]

/-- The generated pointer is the relocation of the fixed recipe for this selector and vertex. -/
theorem Visit.generatedRef (v : Visit n b h K s) (f : Frame) (m : ℕ → ℕ) (i : ℕ)
    (hFrame : f.recipeAt m n b h K s) (ht : v.tripleAt m (f.triples+3*i)) {j : ℕ} (hj : j<f.width) :
    f.refValue m (i*f.width+j) = ((recipe v.selector v.vertex b s)[j]'(by rw [recipe_length,← hFrame.1]; exact hj)).address
      v.base f.zeroAddr f.oneAddr := by
  have hw : 0<f.width := Nat.zero_lt_of_lt hj
  have hd : (i*f.width+j)/f.width = i := by
    simp [Nat.mul_comm i f.width,Nat.mul_add_div hw,Nat.div_eq_of_lt hj]
  have hm : (i*f.width+j)%f.width = j := by simp [Nat.add_mod,Nat.mod_eq_of_lt hj]
  obtain ⟨hb,hs,hv⟩ := ht
  simp only [Frame.refValue,Frame.recipeAddr,hd,hm,hb,hs,hv]
  rw [hFrame.2.2 _ _ _ (by rw [recipe_length,← hFrame.1]; exact hj),resolve_code]

private theorem data_as_bits (xs : List ℕ) (ys : List Bool) (he : xs=ys.map Bool.toNat) :
    xs.map (fun a => decide (a=1)) = ys ∧ ∀ a ∈ xs, a=(decide (a=1)).toNat := by
  subst xs
  constructor
  · simp only [List.map_map]
    convert List.map_id ys
    funext b
    cases b <;> rfl
  · intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl

/-- Every generated request has exactly the physical selected-ID lookup index. -/
theorem Visit.request_index (v : Visit n b h K s) (f : Frame) (m : Memory w) (i : ℕ)
    (hb : VertexAt m v.base v.selector v.vertex v.ends v.supply)
    (hzero : (m f.zeroAddr).val=0) (hone : (m f.oneAddr).val=1) (D : ℕ) :
    (v.request f (readings m) i).index = lookupIndex (selectorOrder n K h) (vertexOrder _) (v.entry D) := by
  have he := recipe_reads_at (D := D) m v.base f.zeroAddr f.oneAddr v.selector v.vertex v.ends v.supply hb hzero hone
  have h := (data_as_bits _ _ he).1
  simp only [List.map_map,Function.comp_def] at h
  rw [DiagonalTallyPacket.Request.index,Visit.request]
  simp only [List.map_map,Function.comp_def,readings]
  exact (congrArg (readDigits 0) h).trans (lookupDigits_index _ _ _)

private theorem refsAt_of_index (m : Memory w) (p : ℕ) (xs : List (ℕ × Bool))
    (h : ∀ j, (hj : j<xs.length) → (m (p+j)).val=xs[j].1 ∧ (m xs[j].1).val=xs[j].2.toNat) :
    digitRefsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    have head := h 0 (by simp)
    refine ⟨by simpa using head.1,by simpa using head.2,ih (p+1) ?_⟩
    intro j hj
    have hx := h j.succ (by simpa using hj)
    rw [List.getElem_cons_succ] at hx
    simpa only [Nat.add_assoc,Nat.add_comm 1 j] using hx

/-- The concrete descriptor and digit vector written by the finite emitter satisfy the
full input predicate of the native lookup loop, with actual local vertex bits. -/
theorem Visit.resident_after_emit (v : Visit n b h K s) (f : Frame) (m m' : Memory w) (i : ℕ)
    (hi : i<f.count) (hFrame : f.recipeAt (readings m) n b h K s)
    (ht : v.tripleAt (readings m) (f.triples+3*i))
    (hb : VertexAt m v.base v.selector v.vertex v.ends v.supply)
    (hz : (m f.zeroAddr).val=0) (ho : (m f.oneAddr).val=1)
    (hbelow : ∀ r ∈ recipe v.selector v.vertex b s, r.address v.base f.zeroAddr f.oneAddr<f.descriptors)
    (hSep : f.descriptors+2*f.count ≤ f.refs) (he : readings m'=f.image (readings m)) :
    (v.request f (readings m) i).resident m' (f.descriptors+2*i) := by
  have len : (v.request f (readings m) i).digits.length = f.width := by
    simp [Visit.request,recipe_length,← hFrame.1]
  have hstart : readings m' (f.descriptors+2*i) = f.refs+i*f.width := by
    rw [he,f.image_descriptor _ hSep (2*i) (by omega)]
    simp [Frame.descValue]
  have hstop : readings m' (f.descriptors+2*i+1) = f.refs+i*f.width+f.width := by
    rw [he, Nat.add_assoc,f.image_descriptor _ hSep (2*i+1) (by omega)]
    simp [Frame.descValue,Nat.mul_add_div (by decide : 0<2),Nat.add_mul,Nat.add_assoc]
  refine ⟨hstart,?_,refsAt_of_index m' _ _ ?_⟩
  · rw [len]; exact hstop
  intro j hj
  rw [len] at hj
  have hlen : j<(recipe v.selector v.vertex b s).length := by rw [recipe_length,← hFrame.1]; exact hj
  let r := (recipe v.selector v.vertex b s)[j]
  have rmem : r ∈ recipe v.selector v.vertex b s := List.getElem_mem hlen
  let addr := r.address v.base f.zeroAddr f.oneAddr
  have hidx : i*f.width+j < f.count*f.width := by
    have h := Nat.mul_le_mul_right f.width hi
    rw [Nat.succ_mul] at h; omega
  have first : readings m' (f.refs+i*f.width+j) = addr := by
    rw [he,Nat.add_assoc,f.image_ref _ _ hidx,v.generatedRef f _ i hFrame ht hj]
  have current : readings m' addr = readings m addr := by
    rw [he,f.image_before _ (by omega) _ (hbelow r rmem)]
  have eq := recipe_reads_at (D := 0) m v.base f.zeroAddr f.oneAddr v.selector v.vertex v.ends v.supply hb hz ho
  have hv := (data_as_bits _ _ eq).2 (readings m addr) (List.mem_map.mpr ⟨r,rmem,rfl⟩)
  simp only [Visit.request,List.getElem_map]
  exact ⟨first,current.trans hv⟩

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyPacketResult
section
/-! # Producing the actual cube gadget IDs from the physical packet assignments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA Cube Cube.Tally DiagonalTallyPacket

variable {w n b h K s D : ℕ}

/-- The two linked finite programs first generate local physical references and then
read each vertex's selected gadget ID. -/
def producePacketIDs : Code := .seq emitReferences packetLookup

private theorem supplied_ofFn {N : ℕ} (m : Memory w) (table limit p : ℕ) (r : Fin N → Request)
    (hf : ∀ i, p+2*i.val+2 ≤ limit ∧ (r i).start+(r i).digits.length ≤ limit ∧
      (∀ d ∈ (r i).digits, d.1<limit) ∧ table+(r i).index<limit ∧ (r i).resident m (p+2*i.val)) :
    supplied m table limit p (List.ofFn r) := by
  induction N generalizing p with
  | zero => simp [supplied]
  | succ N ih =>
    rw [List.ofFn_succ]
    have h0 := hf 0
    simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero] at h0
    refine ⟨h0.1,h0.2.1,h0.2.2.1,h0.2.2.2.1,h0.2.2.2.2,ih (p+2) (fun i => r i.succ) ?_⟩
    intro i
    have hh := hf i.succ
    simpa only [Fin.val_succ,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

private theorem selectedWords_after (m : Memory w) (dst a : ℕ) (xs : List (Word w))
    (ha : dst+xs.length ≤ a) : selectedWords m dst xs a=m a := by
  induction xs generalizing m dst with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at ha
    rw [selectedWords,ih _ _ (by omega),Function.update_of_ne (by omega)]

private theorem written_after (base : ℕ) (val orig : ℕ → ℕ) (len a : ℕ) (h : base+len ≤ a) :
    written base val orig len a=orig a := by
  rw [written,ite_eq_right (by omega)]

/-- End-to-end register-level execution with the full writable address interval bounded on the current team's triples. Each output ID
is the lookup on the actual selector, vertex, attached ends and incident supply words.
The constant finite tables are common to all packets. -/
theorem producePacketIDs_runs_separated (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w)
    (m : Memory w) (f : Frame) (visits : Fin f.count → Visit n b h K s)
    (id : TableEntry n b h K s → ℕ) (table dst D : ℕ)
    (hr : f.resident (readings pub) (readings m)) (fit : f.Fits (readings m) w (pub 0).val)
    (hRecipe : f.recipeAt (readings m) n b h K s)
    (hTriples : ∀ i, (visits i).tripleAt (readings m) (f.triples+3*i.val))
    (hBanks : ∀ i, VertexAt m (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (hz : (m f.zeroAddr).val=0) (ho : (m f.oneAddr).val=1)
    (below : ∀ i, ∀ r ∈ recipe (visits i).selector (visits i).vertex b s,
      r.address (visits i).base f.zeroAddr f.oneAddr<f.descriptors)
    (h47 : (m ((pub 0).val+47)).val=table) (h71 : (m ((pub 0).val+71)).val=dst)
    (hTable : ∀ k < 2^argumentWidth n b h K s,
      (m (table+k)).val=idTable (selectorOrder n K h) (vertexOrder _) id k)
    (tableFit : table+2^argumentWidth n b h K s ≤ f.descriptors)
    (separate : f.refs+f.count*f.width ≤ dst) (room : dst+f.count < 2^w) :
    ∃ es t m', Runs pub mac producePacketIDs bank m es t m' ∧
      traceCost es ≤ DiagonalTallyPacketEmit.setup.slots + DiagonalTallyPacket.setup.slots + 4 +
        f.count*(2*(descStep.slots+1)+11) + (f.count*f.width)*(refStep.slots+1+8) ∧
      (∀ i : Fin f.count, (m' (dst+i.val)).val = id ((visits i).entry D)) ∧
      (∀ a, a<f.descriptors ∨ dst+f.count ≤ a → m' a = m a) ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) := by
  obtain ⟨a,t,mt,ra,ha,image,_⟩ := emitReferences_runs pub mac bank m f hr fit
  let rq (i : Fin f.count) := (visits i).request f (readings m) i.val
  let rs := List.ofFn rq
  have hlen : rs.length=f.count := List.length_ofFn
  have widths (i : Fin f.count) : (rq i).digits.length=f.width := by
    simp [rq,Visit.request,recipe_length,← hRecipe.1]
  have total : (rs.map fun r => r.digits.length).sum=f.count*f.width := by
    simp [rs,List.map_ofFn,Function.comp_def,widths,List.ofFn_const]
  have hd := fit.outputs
  have hFrame := fit.frameBefore
  have hpre (i : ℕ) (hi : i<f.descriptors) : mt i=m i := by
    apply Fin.ext
    change readings mt i = readings m i
    rw [image,f.image_before _ (by omega) _ hi]
  obtain ⟨hcount,_,_,_,hdesc,_,_,_,_⟩ := hr
  have frame : DiagonalTallyPacket.frameAt pub mt f.descriptors dst table rs.length := by
    rw [hlen]
    refine ⟨?_,?_,?_,?_⟩
    all_goals rwa [hpre _ (by omega)]
  have allRows := supplied_ofFn mt table dst f.descriptors rq (by
    intro i
    have hblock := Nat.mul_le_mul_right f.width i.isLt
    rw [Nat.succ_mul] at hblock
    have hidx := (visits i).request_index f m i.val (hBanks i) hz ho D
    have bound := lookupIndex_lt ((visits i).entry D)
    refine ⟨by have := i.isLt; omega,?_,?_,?_,?_⟩
    · rw [widths]; change f.refs+i.val*f.width+f.width ≤ dst; omega
    · intro d hm
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
      exact (below i r hr).trans_le (by omega)
    · change table+((visits i).request f (readings m) i.val).index < dst
      rw [hidx]; omega
    · exact (visits i).resident_after_emit f m mt i.val i.isLt hRecipe (hTriples i) (hBanks i)
        hz ho (below i) hd image)
  obtain ⟨btrace,z,rb,hb,_⟩ := packetLookup_runs pub mac t mt rs f.descriptors dst table dst frame allRows
    le_rfl (by omega) (by rw [hlen]; omega) (by rwa [hlen])
  have run := ra.seq rb
  refine ⟨_,_,_,run,?_,?_,?_,DiagonalTallyRAM.ordinary_run (show DiagonalTallyRAM.ordinary producePacketIDs = true by decide) run⟩
  · rw [show traceCost (a++btrace) = traceCost a+traceCost btrace from VPVNP.RAMBuckets.cost_append ..]
    rw [hlen,total] at hb
    nlinarith only [ha,hb]
  · intro i
    have hi : i.val < (rs.map fun r => mt (table+r.index)).length := by simp [hlen]
    rw [selectedWords_at _ _ _ _ hi,List.getElem_map]
    have he : rs[i.val] = rq i := List.getElem_ofFn ..
    rw [he]
    have hidx := (visits i).request_index f m i.val (hBanks i) hz ho D
    change (mt (table+((visits i).request f (readings m) i.val).index)).val=_
    rw [hidx,hpre _ (by have := lookupIndex_lt ((visits i).entry D); omega),
      hTable _ (lookupIndex_lt ((visits i).entry D)),← lookupDigits_index,idTable_lookup]
  · intro p hp
    rcases hp with before | after
    · rw [selectedWords_before _ _ _ _ (by omega),hpre p before]
    · rw [selectedWords_after _ _ _ _ (by simpa [hlen] using after)]
      apply Fin.ext
      change readings mt p=readings m p
      rw [image,Frame.image,written_after _ _ _ _ _ (by omega),written_after _ _ _ _ _ (by omega)]


/-- End-to-end register-level execution on the current team's triples. Each output ID
is the lookup on the actual selector, vertex, attached ends and incident supply words.
The constant finite tables are common to all packets. -/
theorem producePacketIDs_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w)
    (m : Memory w) (f : Frame) (visits : Fin f.count → Visit n b h K s)
    (id : TableEntry n b h K s → ℕ) (table dst D : ℕ)
    (hr : f.resident (readings pub) (readings m)) (fit : f.Fits (readings m) w (pub 0).val)
    (hRecipe : f.recipeAt (readings m) n b h K s)
    (hTriples : ∀ i, (visits i).tripleAt (readings m) (f.triples+3*i.val))
    (hBanks : ∀ i, VertexAt m (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (hz : (m f.zeroAddr).val=0) (ho : (m f.oneAddr).val=1)
    (below : ∀ i, ∀ r ∈ recipe (visits i).selector (visits i).vertex b s,
      r.address (visits i).base f.zeroAddr f.oneAddr<f.descriptors)
    (h47 : (m ((pub 0).val+47)).val=table) (h71 : (m ((pub 0).val+71)).val=dst)
    (hTable : ∀ k < 2^argumentWidth n b h K s,
      (m (table+k)).val=idTable (selectorOrder n K h) (vertexOrder _) id k)
    (tableFit : table+2^argumentWidth n b h K s ≤ f.descriptors)
    (separate : f.refs+f.count*f.width ≤ dst) (room : dst+f.count < 2^w) :
    ∃ es t m', Runs pub mac producePacketIDs bank m es t m' ∧
      traceCost es ≤ DiagonalTallyPacketEmit.setup.slots + DiagonalTallyPacket.setup.slots + 4 +
        f.count*(2*(descStep.slots+1)+11) + (f.count*f.width)*(refStep.slots+1+8) ∧
      (∀ i : Fin f.count, (m' (dst+i.val)).val = id ((visits i).entry D)) ∧
      (∀ a < f.descriptors, m' a = m a) ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) := by
  obtain ⟨es,t,m',run,cost,vals,keep,trace⟩ := producePacketIDs_runs_separated pub mac bank m f visits
    id table dst D hr fit hRecipe hTriples hBanks hz ho below h47 h71 hTable tableFit separate room
  exact ⟨es,t,m',run,cost,vals,fun a ha => keep a (.inl ha),trace⟩

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeConstants
section
/-! # The cube recipe and table-position literals used by the signed evaluator

The finite identity fixes the order of summands, vertices and input digits.
The two arrays below contain only relative addresses and integer position
numbers. Their contents can be synthesized by a finite sequence of ordinary
word instructions independently of the input length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM VPVNP.MotifBase Cube Cube.Tally
open DiagonalTallyPacketEmit

variable {n b h K s : ℕ}

/-- Number of words in the flattened selector, vertex and digit recipe table. -/
noncomputable def recipeCount (n b h K s : ℕ) : ℕ :=
  Fintype.card (Selector n K h)*Fintype.card (Vertex (n+1))*argumentWidth n b h K s

/-- The row-major address of a fixed recipe digit. -/
noncomputable def recipeIndex (u : Selector n K h) (v : Vertex (n+1))
    (i : Fin (argumentWidth n b h K s)) : Fin (recipeCount n b h K s) :=
  finProdFinEquiv (finProdFinEquiv (selectorOrder n K h u,vertexOrder (n+1) v),i)

/-- The numeric address agrees with the addressing of the native recipe emitter. -/
theorem recipeIndex_val (u : Selector n K h) (v : Vertex (n+1)) (i : Fin (argumentWidth n b h K s)) :
    (recipeIndex u v i).val =
      ((selectorOrder n K h u).val * Fintype.card (Vertex (n+1))+(vertexOrder _ v).val)*
        argumentWidth n b h K s+i.val := by
  change i.val+argumentWidth n b h K s*((vertexOrder _ v).val+
    Fintype.card (Vertex (n+1))*(selectorOrder n K h u).val) = _
  ring

/-- Decode the static row number and emit the relative reference used in this digit. -/
noncomputable def recipeWord (n b h K s : ℕ) (i : Fin (recipeCount n b h K s)) : ℕ :=
  let (uv,j) := (finProdFinEquiv : _ × Fin (argumentWidth n b h K s) ≃ _).symm i
  let (a,c) := (finProdFinEquiv : Fin (Fintype.card (Selector n K h)) × Fin (Fintype.card (Vertex (n+1))) ≃ _).symm uv
  let u := (selectorOrder n K h).symm a
  let v := (vertexOrder (n+1)).symm c
  ((recipe u v b s)[j.val]'(by rw [recipe_length]; exact j.isLt)).code

/-- The full fixed address recipes, in the exact packed order of the ISA. -/
noncomputable def recipes (n b h K s : ℕ) : List ℕ := List.ofFn (recipeWord n b h K s)

/-- Each fixed native lookup retrieves the specified relative address code. -/
theorem recipeWord_at (u : Selector n K h) (v : Vertex (n+1))
    (i : Fin (argumentWidth n b h K s)) :
    recipeWord n b h K s (recipeIndex u v i) =
      ((recipe u v b s)[i.val]'(by rw [recipe_length]; exact i.isLt)).code := by
  simp [recipeWord,recipeIndex]

/-- Integer table-position number at every possible encoded Boolean input. -/
noncomputable def ids (id : TableEntry n b h K s → ℕ) : List ℕ :=
  List.ofFn fun k : Fin (2^argumentWidth n b h K s) ↦
    idTable (selectorOrder n K h) (vertexOrder (n+1)) id k.val

/-- The fixed code installs the literal zero and one and both complete finite
cube tables into the arrays addressed by the true primary frame. -/
noncomputable def install (id : TableEntry n b h K s → ℕ) : Code := .block [
  Constants.atField 81 [0],Constants.atField 82 [1],
  Constants.atField 79 (recipes n b h K s),Constants.atField 47 (ids id)]

/-- Memory following the four finite tables, without any preloaded value assumptions. -/
noncomputable def image (f : Frame) (idBase : ℕ) (id : TableEntry n b h K s → ℕ)
    (old : ℕ → ℕ) : ℕ → ℕ :=
  Constants.image idBase (ids id) (Constants.image f.recipes (recipes n b h K s)
    (Constants.image f.oneAddr [1] (Constants.image f.zeroAddr [0] old)))

/-- Consecutive disjoint placement after all primary frame words. -/
structure Fits (f : Frame) (w base idBase : ℕ) (id : TableEntry n b h K s → ℕ) : Prop where
  /-- The immutable frame precedes both literal words. -/
  frame : base+112 ≤ f.zeroAddr
  /-- Separate Boolean constants. -/
  zero : f.zeroAddr < f.oneAddr
  /-- Recipes begin after the literal one. -/
  one : f.oneAddr < f.recipes
  /-- Table numbers begin after the fixed recipes. -/
  recipesRoom : f.recipes+(recipes n b h K s).length ≤ idBase
  /-- Last cursor fits. -/
  idsRoom : idBase+(ids id).length < 2^w
  /-- Each fixed recipe code is representable at this word width. -/
  recipeWords : ∀ x ∈ recipes n b h K s, x < 2^w
  /-- Each fixed scalar position number is representable. -/
  idWords : ∀ x ∈ ids id, x < 2^w

/-- The four fixed data arrays satisfy exactly the requirements of the native
lookup on a cube vertex. -/
theorem image_values (f : Frame) {w base idBase : ℕ} (id : TableEntry n b h K s → ℕ)
    (old : ℕ → ℕ) (fit : Fits f w base idBase id)
    (width : f.width=argumentWidth n b h K s) (verts : f.vertices=Fintype.card (Vertex (n+1))) :
    f.recipeAt (image f idBase id old) n b h K s ∧
    (∀ j<2^argumentWidth n b h K s, image f idBase id old (idBase+j) =
      idTable (selectorOrder n K h) (vertexOrder (n+1)) id j) ∧
    image f idBase id old f.zeroAddr=0 ∧ image f idBase id old f.oneAddr=1 := by
  let m₀ := Constants.image f.zeroAddr [0] old
  let m₁ := Constants.image f.oneAddr [1] m₀
  let mr := Constants.image f.recipes (recipes n b h K s) m₁
  have before (a : ℕ) (ha : a < f.recipes) : image f idBase id old a = m₁ a := by
    have hr := fit.recipesRoom
    exact (Constants.image_outside _ _ mr _ (Or.inl (by omega))).trans
      (Constants.image_outside _ _ m₁ _ (Or.inl ha))
  refine ⟨⟨width,verts,?_⟩,?_,?_,?_⟩
  · intro u v j hj
    let k := recipeIndex u v (b := b) (s := s) ⟨j,(recipe_length u v b s) ▸ hj⟩
    have hi : k.val < (recipes n b h K s).length := by simpa only [recipes,List.length_ofFn] using k.isLt
    have eq := Constants.image_at f.recipes (recipes n b h K s) m₁ ⟨k.val,hi⟩
    change mr (f.recipes+k.val) = _ at eq
    have keep := Constants.image_outside idBase (ids id) mr (f.recipes+k.val)
      (Or.inl (by have := fit.recipesRoom; omega))
    rw [verts,width,Nat.add_assoc f.recipes _ j,← recipeIndex_val u v (b := b) (s := s) ⟨j,(recipe_length u v b s) ▸ hj⟩]
    exact keep.trans (eq.trans (by simpa only [recipes,List.getElem_ofFn] using recipeWord_at u v ⟨j,_⟩))
  · intro j hj
    have hi : j < (ids id).length := by simpa only [ids,List.length_ofFn] using hj
    exact (Constants.image_at idBase (ids id) mr ⟨j,hi⟩).trans (by simp only [ids,List.getElem_ofFn])
  · rw [before _ (fit.zero.trans fit.one),show m₁ f.zeroAddr=m₀ f.zeroAddr from
      Constants.image_outside _ _ _ _ (.inl fit.zero)]
    exact Function.update_self ..
  · rw [before _ fit.one]
    exact Function.update_self ..

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeConstantRun
section
/-! # Native installation of the cube lookup operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Constants

/-- Loading a static binary word uses only unsigned returning operations. -/
theorem literal_unsigned (ds : List Bool) : (literal ds).unsigned = true ∧
    (literal ds).withoutAccept = true := by
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih => cases b <;> simp [literal,Code.unsigned,Code.withoutAccept,ih.1,ih.2]

/-- Installing any fixed table takes only unsigned ordinary word instructions
and always uses the enclosing table's final continuation. -/
theorem atField_unsigned (field : VPVNP.BurstRAM.Word 8) (xs : List ℕ) :
    (atField field xs).unsigned = true ∧ (atField field xs).withoutAccept = true := by
  have loop : (emitWords xs).unsigned = true ∧ (emitWords xs).withoutAccept = true := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons a as ih => simp [emitWords,emitWord,Code.unsigned,Code.withoutAccept,
        (literal_unsigned (digits a)).1,(literal_unsigned (digits a)).2,ih.1,ih.2]
  simpa only [atField,readFrame,Code.block,Code.unsigned,Code.withoutAccept,Bool.true_and] using loop

end RoutingISA.Constants

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM Cube Cube.Tally DiagonalTallyPacketEmit

variable {n b h K s w : ℕ}

/-- Four real frame pointers designate the fixed lookup constants. -/
def Fields (f : Frame) (base idBase : ℕ) (mem : ℕ → ℕ) : Prop :=
  mem (base+81)=f.zeroAddr ∧ mem (base+82)=f.oneAddr ∧ mem (base+79)=f.recipes ∧ mem (base+47)=idBase

private theorem after_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (field : Word 8) (xs : List ℕ) (p : ℕ) (old : ℕ → ℕ) (st : Bank w) (m : Memory w)
    (actual : readings m=old) (hf : readings pub 0+field.val<2^w) (hp : old (readings pub 0+field.val)=p)
    (hw : 1<2^w) (room : p+xs.length<2^w) (values : ∀ x∈xs,x<2^w) :
    BoundedRun pub mac (Constants.atField field xs) st m (Constants.atField field xs).slots
      (fun z ↦ z.mem=Constants.image p xs old) :=
  (Constants.atField_run pub mac st m field xs p hf (actual ▸ hp) hw room values).mono le_rfl
    (fun z hz ↦ by rwa [actual] at hz)

/-- All four constant arrays are produced by actual ordinary instructions at
the announced addresses. The complete cost is bounded by the size of this
fixed fragment, which depends only on the chosen cube identity. -/
theorem install_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (st : Bank w) (m : Memory w)
    (f : Frame) (idBase : ℕ) (id : TableEntry n b h K s → ℕ)
    (fit : Fits f w (readings pub 0) idBase id) (fields : Fields f (readings pub 0) idBase (readings m)) :
    BoundedRun pub mac (install id) st m (install id).slots (fun z ↦ z.mem=image f idBase id (readings m)) := by
  let base := readings pub 0
  let orig := readings m
  let m₀ := Constants.image f.zeroAddr [0] orig
  let m₁ := Constants.image f.oneAddr [1] m₀
  let mr := Constants.image f.recipes (recipes n b h K s) m₁
  obtain ⟨zAddr,oAddr,rAddr,iAddr⟩ := fields
  have fb : base+112 ≤ f.zeroAddr := fit.frame
  have zo := fit.zero
  have ore := fit.one
  have ri := fit.recipesRoom
  have iw := fit.idsRoom
  have hw : 1 < 2^w := by omega
  have frame₀ (j : ℕ) (hj : j ≤ 111) : m₀ (base+j)=orig (base+j) :=
    Constants.image_outside _ _ _ _ (.inl (by omega))
  have frame₁ (j : ℕ) (hj : j ≤ 111) : m₁ (base+j)=orig (base+j) :=
    (Constants.image_outside _ _ _ _ (.inl (by omega))).trans (frame₀ j hj)
  have frameR (j : ℕ) (hj : j ≤ 111) : mr (base+j)=orig (base+j) :=
    (Constants.image_outside _ _ _ _ (.inl (by omega))).trans (frame₁ j hj)
  have addr (j : Word 8) (h : j.val ≤ 111) : readings pub 0+j.val < 2^w := by change base+j.val<_; omega
  have h₀ := after_run pub mac 81 [0] f.zeroAddr orig st m rfl (addr _ (by decide)) zAddr hw
    (by simp; omega) (by simp)
  have h₁ (u : Bank w) (mu : Memory w) (hm : readings mu=m₀) :=
    after_run pub mac 82 [1] f.oneAddr m₀ u mu hm (addr _ (by decide)) ((frame₀ 82 (by decide)).trans oAddr)
      hw (by simp; omega) (by simpa using hw)
  have hr (u : Bank w) (mu : Memory w) (hm : readings mu=m₁) :=
    after_run pub mac 79 (recipes n b h K s) f.recipes m₁ u mu hm (addr _ (by decide))
      ((frame₁ 79 (by decide)).trans rAddr) hw (by omega) fit.recipeWords
  have hi (u : Bank w) (mu : Memory w) (hm : readings mu=mr) :=
    after_run pub mac 47 (ids id) idBase mr u mu hm (addr _ (by decide)) ((frameR 47 (by decide)).trans iAddr)
      hw iw fit.idWords
  exact h₀.seq (fun u mu hu ↦ (h₁ u mu hu).seq fun v mv hv ↦ (hr v mv hv).seq hi)

/-- The fixed initialization adds neither choices, signs, nor an early accept. -/
theorem install_unsigned (id : TableEntry n b h K s → ℕ) : (install id).unsigned=true ∧
    (install id).withoutAccept=true := by
  have t₀ := Constants.atField_unsigned 81 [0]
  have t₁ := Constants.atField_unsigned 82 [1]
  have tr := Constants.atField_unsigned 79 (recipes n b h K s)
  have ti := Constants.atField_unsigned 47 (ids id)
  simp only [install,Code.block,Code.unsigned,Code.withoutAccept,t₀.1,t₀.2,t₁.1,t₁.2,tr.1,tr.2,ti.1,ti.2,
    Bool.and_self,and_self]

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeConstantArena
section
/-! # Placing the fixed cube lookup tables outside all routed input banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {n b h K s w : ℕ}

/-- Installing the fixed tables leaves every other input or scratch address intact. -/
theorem image_outside (f : Frame) (idBase : ℕ) (id : TableEntry n b h K s → ℕ) (old : ℕ → ℕ)
    (a : ℕ) (zero : a≠f.zeroAddr) (one : a≠f.oneAddr)
    (recipe : a<f.recipes ∨ f.recipes+(recipes n b h K s).length ≤ a)
    (numbers : a < idBase ∨ idBase+(ids id).length ≤ a) : image f idBase id old a = old a := by
  unfold image
  rw [Constants.image_outside _ _ _ _ numbers,Constants.image_outside _ _ _ _ recipe,
    Constants.image_outside _ _ _ _ (show a<f.oneAddr ∨ f.oneAddr+[1].length ≤ a by simp; omega),
    Constants.image_outside _ _ _ _ (show a<f.zeroAddr ∨ f.zeroAddr+[0].length ≤ a by simp; omega)]

/-- A routed bit held below the cube-constant arena survives the constant
initializer between transmission and the owned-group traversal. -/
theorem image_before (f : Frame) (idBase : ℕ) (id : TableEntry n b h K s → ℕ)
    (old : ℕ → ℕ) {base : ℕ} (fit : Fits f w base idBase id) (a : ℕ) (ha : a<f.zeroAddr) :
    image f idBase id old a = old a := by
  have h₁ := fit.zero
  have h₂ := fit.one
  have h₃ := fit.recipesRoom
  exact image_outside f idBase id old a (by omega) (by omega) (.inl (by omega)) (.inl (by omega))

/-- Four contiguous banks, followed by the first free word, with no padding
proportional to the processor length. -/
noncomputable def idBase (fresh n b h K s : ℕ) := fresh+2+(recipes n b h K s).length

/-- One-past address of all immutable finite cube tables. -/
noncomputable def arenaEnd (fresh : ℕ) (id : TableEntry n b h K s → ℕ) :=
  idBase fresh n b h K s+(ids id).length

/-- Preserve the dynamic descriptors and triples and set the fixed operands
to the actual chosen contiguous ranges. -/
noncomputable def inArena (f : Frame) (fresh n b h K s : ℕ) : Frame :=
  { f with
    zeroAddr := fresh
    oneAddr := fresh+1
    recipes := fresh+2
    width := argumentWidth n b h K s
    vertices := Fintype.card (Vertex (n+1)) }

/-- An input-length-independent bound on every immediate table value. -/
noncomputable def valueBound (id : TableEntry n b h K s → ℕ) :=
  (recipes n b h K s).sum+(ids id).sum

private theorem le_sum {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.mem_cons] at hx
    rw [List.sum_cons]
    rcases hx with rfl | hx
    · omega
    · exact (ih hx).trans (Nat.le_add_left _ _)

/-- The whole native installer fits once its end address and its fixed finite
maximum fit. The threshold on values is independent of processor length. -/
theorem inArena_fits (f : Frame) (fresh base : ℕ) (id : TableEntry n b h K s → ℕ)
    (frame : base+112 ≤ fresh) (address : arenaEnd fresh id < 2^w)
    (values : valueBound id < 2^w) :
    Fits (inArena f fresh n b h K s) w base (idBase fresh n b h K s) id := by
  refine ⟨frame,by simp [inArena],by simp [inArena],le_rfl,address,?_,?_⟩
  · intro x hx
    exact ((le_sum hx).trans (Nat.le_add_right _ _)).trans_lt values
  · intro x hx
    exact ((le_sum hx).trans (Nat.le_add_left _ _)).trans_lt values

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRowSetupLiterals
section
/-! # Literal packet parameters for the owned row iterator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open VPVNP.BurstRAM Cube Cube.Tally Constants

/-- Install the selector bit width, number of selectors and packet bank stride. -/
def parameters (n b h K s : ℕ) : Code := .block [
  .constant 57 1, literal (digits (selectorWidth n K h)), .copy 8 58,
  literal (digits (Fintype.card (Selector n K h))), .copy 9 58,
  literal (digits (bankWidth n b h K s)), .copy 16 58]

/-- The fixed parameters are synthesized by deterministic ordinary instructions. -/
theorem parameters_deterministic (n b h K s : ℕ) : (parameters n b h K s).deterministic = true := by
  have det (bits : List Bool) : (literal bits).deterministic = true := by
    induction bits with
    | nil => rfl
    | cons bit bits ih => cases bit <;> simp [literal, Code.deterministic, ih]
  simp [parameters, Code.block, Code.deterministic, det]

/-- Literal synthesis preserves the sign and consumes no branch choices. -/
theorem parameters_unsigned (n b h K s : ℕ) : (parameters n b h K s).unsigned = true := by
  simp [parameters, Code.block, Code.unsigned, (literal_unsigned _).1]

/-- Native synthesis supplies the three packet parameters, retaining all other
caller registers outside the two synthesis registers and preserving memory. -/
theorem parameters_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (n b h K s : ℕ)
    (widthFit : selectorWidth n K h < 2^w) (countFit : Fintype.card (Selector n K h) < 2^w)
    (strideFit : bankWidth n b h K s < 2^w) (hw : 1 < 2^w) :
    BoundedRun pub mac (parameters n b h K s) r m (parameters n b h K s).slots (fun z =>
      z.reg 8 = selectorWidth n K h ∧ z.reg 9 = Fintype.card (Selector n K h) ∧
      z.reg 16 = bankWidth n b h K s ∧
      (∀ j : Reg, j ≠ 8 → j ≠ 9 → j ≠ 16 → j ≠ 57 → j ≠ 58 → z.reg j = readings r j) ∧
      z.mem = readings m) := by
  simp at countFit
  have safe (x : ℕ) (z : NatState) (one : z.reg 57 = 1) (room : x < 2^w) :=
    (literal_word_effect x w (readings pub) z one room).1
  have value (x : ℕ) (z : NatState) (one : z.reg 57 = 1) (room : x < 2^w) :=
    (literal_word_effect x w (readings pub) z one room).2
  apply (Code.runFixed _ pub mac r m ?_).mono le_rfl
  · rintro _ rfl
    simp (config := {decide := true}) [parameters, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, value, widthFit, countFit, strideFit]
    intro j h8 h9 h16 h57 h58
    simp [h8, h9, h16, h57, h58]
  · simp (config := {decide := true}) [parameters, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, NatState.ofWords, value, safe, widthFit, countFit, strideFit, hw]

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRowSetupPacket
section
/-! # Native setup of the strict symbol-pair packet loop -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open Cube Cube.Physical.Owned Cube.Tally VPVNP.BurstRAM

/-- Convert the loaded endpoint count and grouping place into packet trial counts. -/
def packetRadices : Code := .block [.binary .mul 11 10 10,.binary .mul 12 12 12,
  .binary .mul 19 19 13,.binary .mul 19 19 2]

/-- Native packet setup. The static gadget parameters use the fixed literal table;
all layout-dependent operands are loaded from the primary frame and its two arrays. -/
def packet (n b h K s : ℕ) : Code := .seq single (.seq packetRadices (parameters n b h K s))

/-- The initializer never branches on a guessed bit or invokes a private routine. -/
theorem packet_deterministic (n b h K s : ℕ) : (packet n b h K s).deterministic = true := by
  simp only [packet,Code.deterministic,single_swap_deterministic.1,
    show packetRadices.deterministic = true by decide,parameters_deterministic,Bool.and_true]

/-- Neither packet setup nor its fixed scalar construction emits signed events or private choices. -/
theorem packet_unsigned (n b h K s : ℕ) : (packet n b h K s).unsigned = true := by
  simp only [packet,Code.unsigned,show single.unsigned = true by decide,
    show packetRadices.unsigned = true by decide,parameters_unsigned,Bool.and_true]

private theorem held_ne {j : Reg} (hj : Held j) : j ≠ 11 ∧ j ≠ 12 ∧ j ≠ 19 ∧ j ≠ 8 ∧ j ≠ 9 ∧
    j ≠ 16 ∧ j ≠ 57 ∧ j ≠ 58 := by
  simp only [Held,List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with h|h|h|h|h|h|h|h|h|h|h <;> subst j <;> decide

/-- An addressed frame, the selected grouping coordinate and the endpoint registers supply
every input of the packet iterator and its vertex/selector callback. -/
theorem packet_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w)
    (m : Memory w) (l : Layout) (i : Fin (n+1)) (pair : Symbols l.d) (b h K s : ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (trials : packetTrials n l.d l.blocks < 2^w) (widthFit : selectorWidth n K h < 2^w)
    (countFit : Fintype.card (Selector n K h) < 2^w) (strideFit : bankWidth n b h K s < 2^w)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (ha : readings r 14 = pair.val.1.val) (hb : readings r 15 = pair.val.2.val) :
    BoundedRun pub mac (packet n b h K s) r m (packet n b h K s).slots (fun z =>
      Owned.packetReady (blocks := l.blocks) i pair (bankWidth n b h K s) l.bank 0 z ∧
      z.reg 5 = n ∧ z.reg 8 = selectorWidth n K h ∧ z.reg 9 = Fintype.card (Selector n K h) ∧
      (∀ j, Held j → z.reg j = readings r j) ∧ z.mem = readings m) := by
  apply (prepare_run pub mac r m l i loaded fit h0 h1 axis).seq
  rintro t mt ⟨p,keep,mem⟩
  have hi : l.d^i.val ≤ l.d^n := Nat.pow_le_pow_right (Nat.zero_lt_of_lt pair.val.1.isLt) (by omega)
  have place : l.d^i.val*l.d^i.val < 2^w := (Nat.mul_le_mul hi hi).trans_lt fit.endpoints
  have bound : singlePairTrials n l.d*l.blocks*2 = packetTrials n l.d l.blocks := by
    simp only [singlePairTrials,packetTrials,mul_pow]; ac_rfl
  have count : singlePairTrials n l.d*l.blocks*2 < 2^w := bound ▸ trials
  have h10 : readings t 10 = l.d := p.radix
  have h12 : readings t 12 = l.d^i.val := p.place
  have h13 : readings t 13 = l.blocks := p.blocks
  have h19 : readings t 19 = singlePairTrials n l.d := p.trials
  have h2 : readings t 2 = 2 := p.two
  have safe : packetRadices.fixedSafe w (readings pub) (.ofWords t mt) := by
    simp (config := {decide := true}) [packetRadices,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
      Code.safeReadOnly,addressOp,addressOpFits,NatState.ofWords,h10,h12,h13,h19,h2,place,fit.square,count]
    omega
  apply (Code.runFixed packetRadices pub mac t mt safe).seq
  rintro u mu eu
  have ur := congrArg NatState.reg eu
  have um : readings mu = readings mt := congrArg NatState.mem eu
  have ku (j : Reg) (j11 : j ≠ 11) (j12 : j ≠ 12) (j19 : j ≠ 19) : readings u j = readings t j := by
    change (NatState.ofWords u mu).reg j = _
    rw [eu]
    simp [packetRadices,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,j11,j12,j19]
  have u11 : readings u 11 = l.d*l.d := by
    simpa (config := {decide := true}) [packetRadices,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,NatState.ofWords,h10] using congrFun ur 11
  have u12 : readings u 12 = (l.d*l.d)^i.val := by
    simpa (config := {decide := true}) [packetRadices,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,NatState.ofWords,h12,mul_pow] using congrFun ur 12
  have u19 : readings u 19 = packetTrials n l.d l.blocks := by
    simpa (config := {decide := true}) [packetRadices,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,NatState.ofWords,h19,h13,h2,bound] using congrFun ur 19
  have hw : 1 < 2^w := by have h := fit.primary; omega
  apply (parameters_run pub mac u mu n b h K s widthFit countFit strideFit hw).mono le_rfl
  rintro z ⟨w8,c9,stride,kz,zm⟩
  have fixed (j : Reg) (hj : Held j) : z.reg j = readings r j := by
    obtain ⟨j11,j12,j19,j8,j9,j16,j57,j58⟩ := held_ne hj
    exact (kz _ j8 j9 j16 j57 j58).trans ((ku _ j11 j12 j19).trans (keep _ hj))
  have preserved (j : Reg) (j8 : j ≠ 8) (j9 : j ≠ 9) (j16 : j ≠ 16) (j57 : j ≠ 57) (j58 : j ≠ 58)
      (j11 : j ≠ 11) (j12 : j ≠ 12) (j19 : j ≠ 19) : z.reg j = readings t j :=
    (kz _ j8 j9 j16 j57 j58).trans (ku _ j11 j12 j19)
  refine ⟨⟨(fixed _ (by decide)).trans h0,(fixed _ (by decide)).trans h1,?_,?_,?_,?_,?_,
    (fixed _ (by decide)).trans ha,(fixed _ (by decide)).trans hb,stride,?_,?_,?_⟩,?_,w8,c9,fixed,zm.trans (um.trans mem)⟩
  · exact (preserved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.two
  · exact (preserved 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.radix
  · exact (kz 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans u11
  · exact (kz 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans u12
  · exact (preserved 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.blocks
  · exact (preserved 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.bank
  · exact (preserved 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.cursor
  · exact (kz 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans u19
  · exact (preserved 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.dim

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyOperandExprProof
section
/-! # Arithmetic correctness and word bounds for compact tally descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open RoutingISA

variable (f : Frame) (k : Kind) {w : ℕ} (fit : f.Fits k w)
include fit

/-- Every expression for a reference uses a positive divisor exactly when it is executed. -/
theorem refExpr_correct (pub : Arg → ℕ) (z : NatState) (i : ℕ) (h : i<f.nrefs k)
    (load : f.Loaded z.reg) (idx : z.reg 40=i) (unit : z.reg 43=1) :
    (refExpr k).safeReadOnly w pub z.mem z.reg ∧
      (refExpr k).evalNat pub z.mem z.reg 50=f.refValue k i := by
  have hend := fit.externalEnd
  obtain ⟨_,_,width,_,_,_,ext,_,_,_⟩ := load
  cases k with
  | unary =>
    simp [refExpr,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Frame.refValue,ext,idx]
    omega
  | count =>
    change i<f.gadgets*f.width at h
    change f.external+f.gadgets*f.width<2^w at hend
    have hp : 0<f.width := by
      by_contra! hz
      have e : f.width=0 := by omega
      simp [e] at h
    have modlt := Nat.mod_lt i hp
    have modle := Nat.mod_le i f.width
    have divlt := (Nat.div_lt_iff_lt_mul hp).mpr h
    have prod := Nat.mul_le_mul_right f.width (Nat.succ_le_of_lt divlt)
    rw [Nat.succ_mul] at prod
    have split := Nat.div_add_mod' i f.width
    simp [refExpr,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      idx,unit,width,ext,Frame.refValue]
    omega

/-- The physical row contains exactly the five fields expected by the operand
materializer, including the last cursor, on all marked copies and all gadgets. -/
theorem fieldExpr_correct (pub : Arg → ℕ) (z : NatState) (i : ℕ) (h : i<5*f.nrows k)
    (load : f.Loaded z.reg) (idx : z.reg 40=i) (unit : z.reg 43=1) :
    (fieldExpr k).safeReadOnly w pub z.mem z.reg ∧
      (fieldExpr k).evalNat pub z.mem z.reg 50=f.field k i := by
  obtain ⟨par,_,width,zeroAddr,side,copies,_,_,refs,_⟩ := load
  have hsmall := fit.small
  have sBound := fit.sideEnd
  have rBound := fit.refsEnd
  have cBound := fit.coordinateEnd
  have row : i/5<f.nrows k := by omega
  cases k with
  | unary =>
    change i/5<f.marked*f.copies at row
    change f.refs+f.marked*f.copies<2^w at rBound
    have hp : 0<f.copies := by
      by_contra! hz
      have e : f.copies=0 := by omega
      simp [e] at row
    have source : i/5/f.copies<f.marked := (Nat.div_lt_iff_lt_mul hp).mpr row
    by_cases c0 : i%5=0 <;> by_cases c1 : i%5=1 <;> by_cases c2 : i%5=2 <;> by_cases c3 : i%5=3 <;>
      simp [fieldExpr,Frame.field,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
        idx,unit,copies,side,refs,c0,c1,c2,c3] <;> omega
  | count =>
    change i/5<f.gadgets at row
    change f.refs+f.gadgets*f.width<2^w at rBound
    have prod := Nat.mul_le_mul_right f.width (Nat.succ_le_of_lt row)
    rw [Nat.succ_mul] at prod
    by_cases c0 : i%5=0 <;> by_cases c1 : i%5=1 <;> by_cases c2 : i%5=2 <;> by_cases c3 : i%5=3 <;>
      simp [fieldExpr,Frame.field,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
        idx,unit,width,zeroAddr,par,refs,c0,c1,c2,c3] <;> omega

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI
end
