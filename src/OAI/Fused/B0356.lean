-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0338
import OAI.Fused.B0104
import OAI.Fused.B0339
import OAI.Fused.B0298x0
import OAI.Fused.B0313
import OAI.Fused.B0269x0
import OAI.Fused.B0221
import OAI.Fused.B0208
import OAI.Fused.B0321x1
import OAI.Computability.BorderVNP.FiniteEvaluatorHistories
import OAI.Fused.B0340x0
import OAI.Fused.B0324
import OAI.Fused.B0343
import OAI.Fused.B0304a

-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeWord
section
/-! # One fixed deck word for each selected cube field element

A deck entry encodes one binary count digit for every field element. Exactly one
digit is set. A sufficiently wide physical word is the complete compact packet,
including its terminator, so the same scalar routine used at cells can multiply
one actual selected cube entry in a single word read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeWord

open VPVNP BurstRAM RoutingISA FiniteScalarRounds FiniteScalarLibrary FieldProcessor
open scoped BigOperators Classical
open private frame_length from OAI.Fused.B0224x1

variable {F : Type*} [Field F] [Fintype F]

/-- The single count digit of the selected field element. -/
noncomputable def indicator (v : F) : Index F → Fin 1 → Bool := fun i _ => decide (i = Fintype.equivFin F v)

/-- Integer stored in the common fixed cube table. It is independent of the
runtime RAM word width, number of packets, and batch size. -/
noncomputable def encode (v : F) : ℕ := TapeWord.value (CompactFrame.frameBits (stream F (indicator v)))

omit [Field F] in
/-- The fixed deck word uses no more than the framed single row of field IDs. -/
theorem encode_lt (v : F) : encode v < 2^(2*Fintype.card F+1) := by
  simpa only [encode,frame_length,stream_length,one_mul] using TapeWord.value_lt (CompactFrame.frameBits (stream F (indicator v)))

/-- The scalar product represented by the one count digit is the actual field value. -/
theorem indicator_value (v : F) :
    (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (indicator v i))) = v := by
  rw [Finset.prod_eq_single (Fintype.equivFin F v)]
  · simp [indicator,List.ofFn_succ,FieldPowers.digits]
  · intro j _ ne
    simp [indicator,ne,List.ofFn_succ,FieldPowers.digits]
  · simp

omit [Field F] in
/-- A word fetched from the actual field deck is exactly the complete physical
packed argument expected by the private scalar routine. -/
theorem pack_eq {w : ℕ} (v : F) (word : Word w) (wide : 2*Fintype.card F<w) (read : word.val = encode v) :
    CompactFrame.pack w (stream F (indicator v)) = [word] := by
  let xs := stream F (indicator v)
  have hlen : xs.length=Fintype.card F := by simp only [xs,stream_length,one_mul]
  have hw : 0<w := by omega
  have len : (CompactFrame.pack w xs).length=1 := by
    rw [CompactFrame.length_pack,← CompactFrame.wordCount,CompactFrame.wordCount_terminator hw,hlen,Nat.div_eq_of_lt wide]
  obtain ⟨u,hu⟩ := List.length_eq_one_iff.mp len
  have hb := CompactFrame.inputBits_pack hw xs
  rw [hu] at hb
  have actual : TeamPrivateCall.inputBits [u] = wordBits u := by
    simp [TeamPrivateCall.inputBits,wordBits,LiveHeader.testBit_wordBits]
  rw [actual] at hb
  have vEq := congrArg TapeWord.value hb
  simp only [TapeWord.value_wordBits,TapeWord.value_append,TapeWord.value_zeros,Nat.mul_zero,Nat.add_zero] at vEq
  have eq : u=word := Fin.ext (vEq.trans read.symm)
  change CompactFrame.pack w xs = [word]
  rw [hu,eq]

variable {w m : ℕ} {Q : Type}

/-- At this physical one-word call the only admitted private script is empty.
The true terminal contributes exactly the field scalar, including zero. -/
theorem returned (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (old : FieldProcessor.Returns Q (Option Bool) F m 8) (v : F) (word : Word w) (event : TeamRAM.Event w)
    (wide : 2*Fintype.card F<w) (read : word.val = encode v) (words : event.old=[word]) (fuel : ℕ)
    (clock : 2*Fintype.card F<fuel) :
    (∀ bs, TeamSiteEvents.macros (combine F lib) fuel 1 [word] bs = if bs.isEmpty then some .plus else none) ∧
    FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel event =
      if event.choices.isEmpty then some v else none := by
  have packet := pack_eq v word wide read
  have hw : 0<w := by omega
  have bound : 2*1*Fintype.card F < fuel := by simpa using clock
  constructor
  · intro bs
    rw [← packet]
    exact macro_one F lib (indicator v) hw fuel bound bs
  · rw [scalar_return F lib old (indicator v) hw event fuel (words.trans packet.symm) bound,indicator_value]

end FiniteEvaluator.CubeWord

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubePacket
section
/-! # Native cube table lookup and field multiplication

The real packet reference emitter and gather inspect the assigned incident
bits. The common finite deck contains a one-word encoding of each field value,
so a second pass consumes exactly the selected words with one private call
per owned vertex, retaining a successful zero-valued entry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubePacket

open VPVNP.BurstRAM RoutingISA TeamRAM TeamContraction FieldProcessor
open DiagonalTallyPacketEmit BorderVNP.Cube BorderVNP.Cube.Tally FiniteScalarLibrary
open scoped BigOperators Classical
open private noBursts from OAI.Fused.B0326

variable {n b h K s w m : ℕ} {Q : Type} {F : Type*} [Field F] [Fintype F]

/-- The fixed packet table lookup followed immediately by the actual scalar calls. -/
def code : Code := .seq producePacketIDs CubeScan.code

/-- Physical source of the selected cube entries owned by one team. -/
structure Inputs (n b h K s : ℕ) (F : Type*) where
  /-- Header addresses and owned vertex count. -/
  frame : DiagonalTallyPacketEmit.Frame
  /-- Native visit triples with their actual selectors, vertices and attached bit inputs. -/
  visits : Fin frame.count → Visit n b h K s
  /-- The fixed finite scalar of each cube table row. -/
  entry : TableEntry n b h K s → F
  /-- Start of the scalar table words in shared memory. -/
  table : ℕ
  /-- Start of the owned selected-word column. -/
  dst : ℕ
  /-- Antipodal demand offset. -/
  demand : ℕ

variable (X : Inputs n b h K s F)

/-- Actual frame, incident bits, recipes and fixed lookup words before the native
selection scan. Each entry maps to its own ordinary natural word. -/
structure WordPrepared (id : TableEntry n b h K s → ℕ) (pub : Arg → Word w) (mem : Memory w) : Prop where
  frame : X.frame.resident (readings pub) (readings mem)
  fits : X.frame.Fits (readings mem) w (pub 0).val
  recipe : X.frame.recipeAt (readings mem) n b h K s
  triples : ∀ i, (X.visits i).tripleAt (readings mem) (X.frame.triples+3*i.val)
  banks : ∀ i, VertexAt mem (X.visits i).base (X.visits i).selector (X.visits i).vertex (X.visits i).ends (X.visits i).supply
  zero : (mem X.frame.zeroAddr).val=0
  one : (mem X.frame.oneAddr).val=1
  below : ∀ i, ∀ r ∈ Cube.Tally.recipe (X.visits i).selector (X.visits i).vertex b s,
    r.address (X.visits i).base X.frame.zeroAddr X.frame.oneAddr<X.frame.descriptors
  tableWord : (mem ((pub 0).val+47)).val=X.table
  dstWord : (mem ((pub 0).val+71)).val=X.dst
  deck : ∀ k < 2^argumentWidth n b h K s, (mem (X.table+k)).val =
    idTable (selectorOrder n K h) (vertexOrder _) id k
  tableFit : X.table+2^argumentWidth n b h K s ≤ X.frame.descriptors
  separate : X.frame.refs+X.frame.count*X.frame.width ≤ X.dst
  room : X.dst+X.frame.count < 2^w

/-- The finite scalar program consumes the one-hot framing of each selected field value. -/
abbrev Prepared (pub : Arg → Word w) (mem : Memory w) :=
  WordPrepared X (fun e => CubeWord.encode (X.entry e)) pub mem

/-- Total actual work of the reference generation, lookup and scalar scan. -/
def Inputs.cost :=
  DiagonalTallyPacketEmit.setup.slots+DiagonalTallyPacket.setup.slots+4+
    X.frame.count*(2*(descStep.slots+1)+11)+(X.frame.count*X.frame.width)*(refStep.slots+1+8) +
    (CubeScan.setup.slots+5*X.frame.count+1)

/-- Native value of one visit read from its real selector and vertex arguments. -/
def Inputs.scalar (i : Fin X.frame.count) : F := X.entry ((X.visits i).entry X.demand)

/-- One genuine chronological native return on the true lookup deck, with the
exact field product of the assigned vertex entries. It consumes no private
choices, makes only one-word private calls, and is the only successful trace. -/
theorem run (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (old : Returns Q (Option Bool) F m 8) (fuel : ℕ) (bank : Bank w) (mem : Memory w)
    (prepared : Prepared X pub mem) (wide : 2*Fintype.card F<w) (clock : 2*Fintype.card F<fuel) :
    let mac := TeamSiteEvents.macros (combine F lib) fuel
    ∃ es z mz, Runs pub mac code bank mem es z mz ∧ Within X.cost 1 0 es ∧
      weight pub (combine F lib) (returns F lib old) fuel code bank es = ∏ i, X.scalar i ∧
      (∀ a < X.frame.descriptors, mz a = mem a) ∧
      ∀ fs t mt, Runs pub mac code bank mem fs t mt → fs=es ∧ t=z ∧ mt=mz := by
  intro mac
  obtain ⟨pre,t,mt,look,cost,atWord,keep,ordinary⟩ := producePacketIDs_runs pub mac bank mem X.frame X.visits
    (fun e => CubeWord.encode (X.entry e)) X.table X.dst X.demand prepared.frame prepared.fits prepared.recipe prepared.triples
    prepared.banks prepared.zero prepared.one prepared.below prepared.tableWord prepared.dstWord prepared.deck prepared.tableFit prepared.separate prepared.room
  have bounds := prepared.fits.frameBefore
  have finish := prepared.fits.room
  have outputs := prepared.fits.outputs
  have froom : (pub 0).val+71<2^w := by omega
  have num : (mt ((pub 0).val+46)).val = X.frame.count := (congrArg Fin.val (keep _ (by omega))).trans prepared.frame.1
  have ptr : (mt ((pub 0).val+71)).val = X.dst := (congrArg Fin.val (keep _ (by omega))).trans prepared.dstWord
  have read (i : Fin X.frame.count) := CubeWord.returned lib old (X.scalar i) (mt (X.dst+i.val))
    (CubeScan.event mt (X.dst+i.val)) wide (atWord i) rfl fuel clock
  obtain ⟨post,z,scan,scost,events,clean,unique⟩ := CubeScan.run pub mac t mt froom num ptr prepared.room.le
    (fun i hi => (read ⟨i,hi⟩).1)
  have fields : weight pub (combine F lib) (returns F lib old) fuel CubeScan.code t post = ∏ i, X.scalar i := by
    rw [positive_weight 1 pub _ _ fuel scan (by decide) (fun e he => (clean e he).2)]
    have flags : (burst (w := w)) = FiniteScalarBatch.isBurst := by
      funext e; rcases e with ⟨a,bs,ys,sg⟩; cases a <;> rfl
    rw [flags]
    change ((FiniteScalarBatch.bursts post).map _).prod = _
    rw [events,List.map_map]
    let out (i : ℕ) := (FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel (CubeScan.event mt (X.dst+i))).getD 0
    have col : (List.range X.frame.count).map out = List.ofFn X.scalar := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        have bi : i < X.frame.count := by simpa using hi
        simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
        have v := (read ⟨i,bi⟩).2
        change FieldProcessor.returned _ _ _ _ = some (X.scalar ⟨i,bi⟩) at v
        simp [out,v]
    change ((List.range X.frame.count).map out).prod = _
    rw [col,List.prod_ofFn]
  have neutral : weight pub (combine F lib) (returns F lib old) fuel producePacketIDs bank pre = 1 := by
    rw [positive_weight 1 pub _ _ fuel look (by decide) (fun e he => (ordinary e he).2.1)]
    have empty := noBursts look (by decide)
    have flags : (burst (w := w)) = FiniteScalarBatch.isBurst := by
      funext e; rcases e with ⟨a,bs,ys,sg⟩; cases a <;> rfl
    rw [flags]
    change ((FiniteScalarBatch.bursts pre).map _).prod = _
    rw [empty]; rfl
  refine ⟨pre++post,z,mt,look.seq scan,⟨?_,?_,?_⟩,?_,keep,?_⟩
  · exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost scost)
  · intro e he
    exact (List.mem_append.mp he).elim (fun h => (ordinary e h).2.2 ▸ Nat.zero_le 1) (CubeScan.burst_bound events e)
  · intro e he
    rcases List.mem_append.mp he with h | h
    · rw [(ordinary e h).1]; rfl
    · rw [(clean e h).1]; rfl
  · rw [code,weight_seq pub _ _ fuel look scan,neutral,one_mul,fields]
  · intro fs u mu other
    obtain ⟨v,mv,gs,ss,rfl,first,last⟩ := Runs.seq_iff.mp other
    obtain ⟨rfl,rfl,rfl⟩ := look.unique_of_deterministic (by decide : producePacketIDs.deterministic=true) first
    obtain ⟨rfl,rfl,rfl⟩ := unique ss u mu last
    exact ⟨rfl,rfl,rfl⟩

end FiniteEvaluator.CubePacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeDeck
section
/-! # Native construction and lookup of the finite-field cube deck

The compiled initializer synthesizes each fixed field word from ordinary binary
instructions. A team then reads the word at the selector, vertex and incident
digits actually supplied by its packet assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeDeck

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit
open scoped Classical

variable {F : Type*} [Fintype F] {n b h K s w : ℕ}
variable (table : TableEntry n b h K s → F)

/-- Word stored at the Boolean argument of one physical cube table. -/
noncomputable def entry (e : TableEntry n b h K s) : ℕ := CubeWord.encode (table e)

/-- The common initializer depends on the chosen finite cube identity and table. -/
noncomputable def install : Code := CubeConstants.install (entry table)

variable (f : Frame) (fresh : ℕ)

local notation "frame" => CubeConstants.inArena f fresh n b h K s
local notation "ptr" => CubeConstants.idBase fresh n b h K s
local notation "stop" => CubeConstants.arenaEnd fresh (entry table)

/-- The four physical cube operands at their allocated addresses. -/
structure WordsAt (id : TableEntry n b h K s → ℕ) (mem : ℕ → ℕ) : Prop where
  recipe : Frame.recipeAt frame mem n b h K s
  words : ∀ k < 2^argumentWidth n b h K s, mem (ptr+k) =
    idTable (selectorOrder n K h) (vertexOrder _) id k
  zero : mem fresh = 0
  one : mem (fresh+1) = 1

/-- The finite deck stores the framed one-hot scalar words for its given field. -/
abbrev At (mem : ℕ → ℕ) := WordsAt f fresh (entry table) mem

private theorem word_end (id : TableEntry n b h K s → ℕ) : CubeConstants.arenaEnd fresh id = ptr+2^argumentWidth n b h K s := by
  simp only [CubeConstants.arenaEnd,CubeConstants.ids,List.length_ofFn]

private theorem recipe_addr (u : Selector n K h) (v : Vertex (n+1))
    (j : ℕ) (hj : j < (recipe u v b s).length) :
    fresh+2+((selectorOrder n K h u).val * Fintype.card (Vertex (n+1))+
      (vertexOrder _ v).val)*argumentWidth n b h K s+j < ptr := by
  let i : Fin (argumentWidth n b h K s) := ⟨j,(recipe_length u v b s) ▸ hj⟩
  have index := CubeConstants.recipeIndex_val u v i
  have room := (CubeConstants.recipeIndex u v i).isLt
  change _ = _+j at index
  simp only [CubeConstants.idBase,CubeConstants.recipes,List.length_ofFn]
  omega

/-- The deck survives any intervening computation that preserves its physical
interval. The dynamic frame may change its owned-vertex count and triple bank. -/
theorem WordsAt.preserve (id : TableEntry n b h K s → ℕ) {mem mem' : ℕ → ℕ}
    (actual : WordsAt f fresh id mem) (f' : Frame)
    (keep : ∀ a, fresh ≤ a → a < CubeConstants.arenaEnd fresh id → mem' a = mem a) : WordsAt f' fresh id mem' := by
  have ends := word_end fresh id
  have starts : fresh+2 ≤ ptr := Nat.le_add_right ..
  have leEnd : ptr ≤ CubeConstants.arenaEnd fresh id := ends.symm ▸ Nat.le_add_right _ _
  refine ⟨⟨rfl,rfl,?_⟩,?_,?_,?_⟩
  · intro u v j hj
    have bound := recipe_addr fresh u v j hj
    dsimp only [CubeConstants.inArena]
    exact (keep _ (by omega) (bound.trans_le leEnd)).trans (actual.recipe.2.2 u v j hj)
  · intro k hk
    exact (keep _ (by omega) (by omega)).trans (actual.words k hk)
  · exact (keep _ le_rfl (by omega)).trans actual.zero
  · exact (keep _ (by omega) (by omega)).trans actual.one

/-- Transport the framed finite-scalar deck over its real immutable words. -/
theorem At.preserve {mem mem' : ℕ → ℕ} (actual : At table f fresh mem) (f' : Frame)
    (keep : ∀ a, fresh ≤ a → a < stop → mem' a = mem a) : At table f' fresh mem' :=
  WordsAt.preserve f fresh (entry table) actual f' keep

/-- Four pointers and the two static recipe dimensions in the length-advice
frame. The other frame entries remain available to the other native stages. -/
noncomputable def pointers (old : Fin 81 → Word w) (fresh n b h K s : ℕ) : Fin 81 → Word w :=
  let words := Function.update (Function.update (Function.update (Function.update old 50 (Fin.ofNat _ fresh))
    51 (Fin.ofNat _ (fresh+1))) 48 (Fin.ofNat _ (fresh+2))) 16 (Fin.ofNat _ (CubeConstants.idBase fresh n b h K s))
  Function.update (Function.update words 52 (Fin.ofNat _ (argumentWidth n b h K s))) 53
    (Fin.ofNat _ (Fintype.card (Vertex (n+1))))

/-- The actual 81-word boot image supplies all four initializer pointers. -/
theorem fields_boot (old : Fin 81 → Word w) (base : ℕ) (mem : Memory w)
    (room : ptr < 2^w) :
    CubeConstants.Fields frame base ptr (readings (ExtendedFrame.installed mem base (pointers old fresh n b h K s))) := by
  have starts : fresh+2 ≤ ptr := Nat.le_add_right ..
  have atIndex (j : Fin 81) := congrArg Fin.val (ExtendedFrame.installed_at mem base (pointers old fresh n b h K s) j)
  unfold CubeConstants.Fields
  dsimp only [CubeConstants.inArena,readings]
  refine ⟨?_,?_,?_,?_⟩
  all_goals first | apply (atIndex 50).trans | apply (atIndex 51).trans | apply (atIndex 48).trans | apply (atIndex 16).trans
  all_goals simp (config := {decide := true}) [pointers,Nat.mod_eq_of_lt (show fresh<2^w by omega),
    Nat.mod_eq_of_lt (show fresh+1<2^w by omega),Nat.mod_eq_of_lt (show fresh+2<2^w by omega),Nat.mod_eq_of_lt room]

/-- The recipe dimensions supplied in the boot image agree with the actual cube. -/
theorem dimensions_boot (old : Fin 81 → Word w) (base : ℕ) (mem : Memory w)
    (room : ptr+2^argumentWidth n b h K s < 2^w) :
    let loaded := readings (ExtendedFrame.installed mem base (pointers old fresh n b h K s))
    loaded (base+83)=argumentWidth n b h K s ∧ loaded (base+84)=Fintype.card (Vertex (n+1)) := by
  intro loaded
  have length : argumentWidth n b h K s < 2^w := Nat.lt_two_pow_self.trans
    ((Nat.le_add_left _ _).trans_lt room)
  have vertex : Fintype.card (Vertex (n+1)) < 2^w :=
    (Nat.le_pow_clog (by decide) _).trans_lt ((Nat.pow_le_pow_right (by decide : 0<2)
      (show Nat.clog 2 (Fintype.card (Vertex (n+1))) ≤ argumentWidth n b h K s by unfold argumentWidth; omega)).trans_lt
      ((Nat.le_add_left _ _).trans_lt room))
  have word (j : Fin 81) := congrArg Fin.val (ExtendedFrame.installed_at mem base (pointers old fresh n b h K s) j)
  exact ⟨(word 52).trans (by simp [pointers,Nat.mod_eq_of_lt length]),
    (word 53).trans (by simpa only [pointers,Function.update_self,Fin.val_ofNat] using Nat.mod_eq_of_lt vertex)⟩

/-- A fixed width works for every assignment of field values to this cube
identity. The bound depends only on the recipe shape and the field size. -/
noncomputable def minimumWidth (F : Type*) [Fintype F] (n b h K s : ℕ) : ℕ :=
  max (CubeConstants.recipes n b h K s).sum.size (2*Fintype.card F+1)

/-- All the installer operands fit from the common width threshold and the
one-past address of the fixed deck. This includes unused Boolean table rows. -/
theorem fits (base : ℕ) (frameRoom : base+112 ≤ fresh) (address : stop < 2^w)
    (wide : minimumWidth F n b h K s ≤ w) : CubeConstants.Fits frame w base ptr (entry table) := by
  have values := max_le_iff.mp wide
  refine ⟨frameRoom,by simp [CubeConstants.inArena],by simp [CubeConstants.inArena],le_rfl,address,?_,?_⟩
  · intro x hx
    exact (List.le_sum_of_mem hx).trans_lt ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) values.1))
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    unfold idTable
    split
    · exact (CubeWord.encode_lt _).trans_le (Nat.pow_le_pow_right (by decide) values.2)
    · exact Nat.two_pow_pos _

/-- Native deterministic boot from the four delivered addresses. It constructs
the entire fixed deck in a constant tick budget and preserves the routed input
below the arena. The scalar table contents are never assumed resident. -/
theorem install_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (frameRoom : (pub 0).val+112 ≤ fresh) (address : stop < 2^w)
    (wide : minimumWidth F n b h K s ≤ w)
    (fields : CubeConstants.Fields frame (pub 0).val ptr (readings mem)) :
    ∃ es t mt, Runs pub mac (install table) bank mem es t mt ∧ traceCost es ≤ (install table).slots ∧
      At table f fresh (readings mt) ∧ (∀ a < fresh, mt a = mem a) ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus) := by
  have fit := fits table f fresh (pub 0).val frameRoom address wide
  obtain ⟨es,t,mt,run,cost,image⟩ := CubeConstants.install_run pub mac bank mem frame ptr (entry table) fit fields
  change readings mt = CubeConstants.image frame ptr (entry table) (readings mem) at image
  obtain ⟨rec,deck,zero,one⟩ := CubeConstants.image_values frame (entry table) (readings mem) fit rfl rfl
  refine ⟨es,t,mt,run,cost,?_,?_,run.unsigned_events (CubeConstants.install_unsigned _).1⟩
  · rw [image]; exact ⟨rec,deck,zero,one⟩
  · intro a ha
    apply Fin.ext
    change readings mt a = readings mem a
    rw [image,CubeConstants.image_before frame ptr (entry table) _ fit a ha]

/-- Every actual initializer run has only ordinary, positive events and has a
unique trace, bank and memory endpoint. Its contribution to any field path is one. -/
theorem install_effect [Field F] {Q Γ : Type} {m g : ℕ} (pub : Arg → Word w)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)
    {bank mem es t mt} (run : Runs pub (TeamSiteEvents.macros lib fuel) (install table) bank mem es t mt)
    (cost : traceCost es ≤ (install table).slots) :
    TeamContraction.Within (install table).slots 0 0 es ∧
      weight pub lib ret fuel (install table) bank es = 1 ∧
      ∀ fs u mu, Runs pub (TeamSiteEvents.macros lib fuel) (install table) bank mem fs u mu → fs=es ∧ u=t ∧ mu=mt := by
  have unsigned := (CubeConstants.install_unsigned (entry table)).1
  have det (c : Code) (yes : c.unsigned = true) : c.deterministic = true := by
    induction c <;> simp_all [Code.unsigned,Code.deterministic]
  have deterministic := det (install table) unsigned
  have clean := run.unsigned_events unsigned
  refine ⟨⟨cost,fun e he => (run.deterministic_extra deterministic e he).le,?_⟩,?_,?_⟩
  · intro e he; rw [(clean e he).1]; rfl
  · exact FiniteDiagonal.pathProduct_ordinary_positive _ _ _ _ _ _ _ (TeamRAM.execute_spec run.execute).1
      (FiniteDiagonal.ordinary_of_deterministic run deterministic) (fun e he => (clean e he).2)
  · intro fs u mu other
    exact other.unique_of_deterministic deterministic run

private theorem relative_lt (u : Selector n K h) (v : Vertex (n+1)) {j : ℕ}
    (atDigit : Reference.packet j ∈ Tally.recipe u v b s) : j < bankWidth n b h K s := by
  simp only [Tally.recipe,List.mem_append,List.mem_reverse,List.mem_ofFn] at atDigit
  rcases atDigit with ((⟨i,hi⟩ | lit) | pad) | ⟨i,hi⟩
  · have eq := Reference.packet.inj hi
    have room : selectorWidth n K h ≤ bankWidth n b h K s := by
      unfold bankWidth supplyBase; omega
    exact eq ▸ i.isLt.trans_le room
  · obtain ⟨digit,_,bad⟩ := List.mem_map.mp lit
    cases bad
  · have bad := List.eq_of_mem_replicate pad
    cases bad
  · exact (Reference.packet.inj hi) ▸ rowOffset_lt u v _

private theorem references_below (id : TableEntry n b h K s → ℕ) (visit : Visit n b h K s)
    (endDeck : CubeConstants.arenaEnd fresh id ≤ f.descriptors)
    (bank : visit.base + bankWidth n b h K s ≤ f.descriptors) :
    ∀ r ∈ Tally.recipe visit.selector visit.vertex b s,
      r.address visit.base fresh (fresh+1) < f.descriptors := by
  have p : fresh+2 ≤ ptr := Nat.le_add_right ..
  have bounds : ptr ≤ CubeConstants.arenaEnd fresh id := (word_end fresh id).symm ▸ Nat.le_add_right _ _
  intro r hr
  cases r with
  | literal digit => cases digit <;> dsimp only [Reference.address] <;> omega
  | packet j =>
    have := relative_lt visit.selector visit.vertex hr
    change visit.base+j < _; omega

/-- Actual finite evaluator inputs with the common contiguous deck and runtime
owned-vertex columns. -/
noncomputable def inputs (visits : Fin f.count → Visit n b h K s) (dst demand : ℕ) : CubePacket.Inputs n b h K s F :=
  ⟨frame,visits,table,ptr,dst,demand⟩

omit [Fintype F] in
/-- Assemble the full native cube lookup precondition from the installed deck,
the actual routed packet visits, and ordinary address bounds. All data-dependent
recipe offsets and selected slice bounds are derived from the triples. -/
theorem wordPrepared (id : TableEntry n b h K s → ℕ) (visits : Fin f.count → Visit n b h K s) (dst demand : ℕ)
    (pub : Arg → Word w) (mem : Memory w) (deck : WordsAt f fresh id (readings mem))
    (loaded : Frame.resident frame (readings pub) (readings mem))
    (triples : ∀ i, (visits i).tripleAt (readings mem) (f.triples+3*i.val))
    (banks : ∀ i, VertexAt mem (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (tableWord : (mem ((pub 0).val+47)).val=ptr) (dstWord : (mem ((pub 0).val+71)).val=dst)
    (frameRoom : (pub 0).val+112 ≤ fresh) (tableRoom : CubeConstants.arenaEnd fresh id ≤ f.descriptors)
    (tripleRoom : f.triples+3*f.count ≤ f.descriptors) (banksRoom : ∀ i, (visits i).base+bankWidth n b h K s ≤ f.descriptors)
    (outputs : f.descriptors+2*f.count ≤ f.refs) (separate : f.refs+f.count*argumentWidth n b h K s ≤ dst)
    (room : dst+f.count < 2^w) : CubePacket.WordPrepared (inputs table f fresh visits dst demand) id pub mem := by
  let width := argumentWidth n b h K s
  change f.refs+f.count*width ≤ dst at separate
  let vertices := Fintype.card (Vertex (n+1))
  let total := Fintype.card (Selector n K h)*vertices
  have lePtr : fresh+2 ≤ ptr := Nat.le_add_right ..
  have leEnd : ptr ≤ CubeConstants.arenaEnd fresh id := (word_end fresh id).symm ▸ Nat.le_add_right _ _
  have dataRoom : ptr+2^width ≤ f.descriptors := (word_end fresh id).symm ▸ tableRoom
  have refsRoom : f.refs+f.count*width < 2^w := by omega
  have arenaRoom : f.descriptors < 2^w := by omega
  have below (i : Fin f.count) := references_below f fresh id (visits i) tableRoom (banksRoom i)
  have slice (i : Fin f.count) : (selectorOrder n K h (visits i).selector).val * vertices +
      (vertexOrder _ (visits i).vertex).val < 2^w := by
    have hi := Nat.mul_le_mul_right vertices (selectorOrder n K h (visits i).selector).isLt
    rw [Nat.succ_mul] at hi
    have hv : (vertexOrder _ (visits i).vertex).val < vertices := (vertexOrder _ _).isLt
    have bound : total ≤ 2^width := by
      dsimp only [total,vertices,width,argumentWidth,selectorWidth]
      rw [pow_add,pow_add]
      exact (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)).trans
        (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    change Fintype.card (Selector n K h)*vertices ≤ _ at bound
    omega
  have fits : Frame.Fits frame (readings mem) w (pub 0).val := by
    refine ⟨by dsimp [CubeConstants.inArena]; omega,tripleRoom,?_,outputs,refsRoom,?_,?_⟩
    · intro k hk j hj
      let i : Fin f.count := ⟨k,hk⟩
      obtain ⟨_,sel,vertex⟩ := triples i
      have addr := recipe_addr fresh (visits i).selector (visits i).vertex j
        (by rw [recipe_length]; exact hj)
      unfold Frame.recipeAddr
      dsimp only [CubeConstants.inArena]
      rw [sel,vertex]
      exact addr.trans_le (leEnd.trans tableRoom)
    · intro k hk
      change k < f.count*width at hk
      have pos : 0<width := by by_contra! hz; rw [show width=0 by omega,Nat.mul_zero] at hk; omega
      let i : Fin f.count := ⟨k/width,(Nat.div_lt_iff_lt_mul pos).mpr hk⟩
      let j := k%width
      have hj : j < width := Nat.mod_lt _ pos
      have eq : i.val*width+j=k := Nat.div_add_mod' ..
      have out := (visits i).generatedRef frame (readings mem) i.val deck.recipe (triples i) hj
      change Frame.refValue frame (readings mem) (i.val*width+j) = _ at out
      rw [← eq,out]
      exact (below i _ (List.getElem_mem _)).trans arenaRoom
    · intro k hk
      let i : Fin f.count := ⟨k,hk⟩
      obtain ⟨_,sel,vertex⟩ := triples i
      dsimp only [CubeConstants.inArena]
      rw [sel,vertex]
      exact slice i
  exact ⟨loaded,fits,deck.recipe,triples,banks,deck.zero,deck.one,below,tableWord,dstWord,deck.words,dataRoom,separate,room⟩

/-- The installed scalar framing is the finite evaluator specialization of the native word reader. -/
theorem prepared (visits : Fin f.count → Visit n b h K s) (dst demand : ℕ)
    (pub : Arg → Word w) (mem : Memory w) (deck : At table f fresh (readings mem))
    (loaded : Frame.resident frame (readings pub) (readings mem))
    (triples : ∀ i, (visits i).tripleAt (readings mem) (f.triples+3*i.val))
    (banks : ∀ i, VertexAt mem (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (tableWord : (mem ((pub 0).val+47)).val=ptr) (dstWord : (mem ((pub 0).val+71)).val=dst)
    (frameRoom : (pub 0).val+112 ≤ fresh) (tableRoom : stop ≤ f.descriptors)
    (tripleRoom : f.triples+3*f.count ≤ f.descriptors) (banksRoom : ∀ i, (visits i).base+bankWidth n b h K s ≤ f.descriptors)
    (outputs : f.descriptors+2*f.count ≤ f.refs) (separate : f.refs+f.count*argumentWidth n b h K s ≤ dst)
    (room : dst+f.count < 2^w) : CubePacket.Prepared (inputs table f fresh visits dst demand) pub mem :=
  wordPrepared table f fresh (entry table) visits dst demand pub mem deck loaded triples banks tableWord dstWord
    frameRoom tableRoom tripleRoom banksRoom outputs separate room

end FiniteEvaluator.CubeDeck

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeReadSet
section
/-! # Physical memory words needed by the field cube lookup

The dynamic reference addresses and limits are reconstructed from the live
triples and fixed recipes. The frame entries used by this lookup exclude
the count word written by the owned-cell task builder.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubePacket

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {F : Type*} [Fintype F] {n b h K s w : ℕ}
variable (P : Inputs n b h K s F) {pub : Arg → Word w} {mem mt : Memory w}

/-- Indices of the primary words read by the reference and scalar programs. -/
def frameWords : List ℕ := [45,46,47,71,78,79,80,81,82,83,84]

/-- All address intervals needed by the complete cube lookup. -/
inductive ReadAt (P : Inputs n b h K s F) (pub : Arg → Word w) : ℕ → Prop
  | frame (j : ℕ) (needed : j ∈ frameWords) : ReadAt P pub ((pub 0).val+j)
  | zero : ReadAt P pub P.frame.zeroAddr
  | one : ReadAt P pub P.frame.oneAddr
  | recipe (j : ℕ) (bound : j < (CubeConstants.recipes n b h K s).length) : ReadAt P pub (P.frame.recipes+j)
  | value (j : ℕ) (bound : j < 2^argumentWidth n b h K s) : ReadAt P pub (P.table+j)
  | triple (j : ℕ) (bound : j < 3*P.frame.count) : ReadAt P pub (P.frame.triples+j)
  | bank (i : Fin P.frame.count) (j : ℕ) (bound : j < bankWidth n b h K s) : ReadAt P pub ((P.visits i).base+j)

omit [Fintype F] in
/-- Transport the dynamic lookups using the actual immutable frame, triple
words and packet banks, together with the fixed recipe and scalar tables. -/
theorem word_transfer_of_tables {id : TableEntry n b h K s → ℕ} (original : WordPrepared P id pub mem)
    (fields : ∀ j ∈ frameWords, mt ((pub 0).val+j)=mem ((pub 0).val+j))
    (records : ∀ j < 3*P.frame.count, mt (P.frame.triples+j)=mem (P.frame.triples+j))
    (bank : ∀ i, ∀ j < bankWidth n b h K s, mt ((P.visits i).base+j)=mem ((P.visits i).base+j))
    (recipes : P.frame.recipeAt (readings mt) n b h K s)
    (zero : (mt P.frame.zeroAddr).val=0) (one : (mt P.frame.oneAddr).val=1)
    (deck : ∀ k < 2^argumentWidth n b h K s, (mt (P.table+k)).val =
      idTable (selectorOrder n K h) (vertexOrder _) id k) : WordPrepared P id pub mt := by
  have field (j : ℕ) (hj : j ∈ frameWords) := congrArg Fin.val (fields j hj)
  have orig := original.frame
  dsimp only [Frame.resident,readings] at orig
  obtain ⟨ct,tr,rec,refs,desc,lit0,lit1,wd,vs⟩ := orig
  have frame' : P.frame.resident (readings pub) (readings mt) :=
    ⟨(field 46 (by decide)).trans ct,(field 78 (by decide)).trans tr,(field 79 (by decide)).trans rec,
      (field 80 (by decide)).trans refs,(field 45 (by decide)).trans desc,(field 81 (by decide)).trans lit0,
      (field 82 (by decide)).trans lit1,(field 83 (by decide)).trans wd,(field 84 (by decide)).trans vs⟩
  have triple (i : Fin P.frame.count) (j : ℕ) (hj : j<3) :
      readings mt (P.frame.triples+3*i.val+j)=readings mem (P.frame.triples+3*i.val+j) := by
    rw [Nat.add_assoc]
    exact congrArg Fin.val (records _ (by have := i.isLt; omega))
  have triples (i : Fin P.frame.count) : (P.visits i).tripleAt (readings mt) (P.frame.triples+3*i.val) := by
    obtain ⟨a,b,c⟩ := original.triples i
    exact ⟨(triple i 0 (by decide)).trans a,(triple i 1 (by decide)).trans b,(triple i 2 (by decide)).trans c⟩
  have banks (i : Fin P.frame.count) :
      VertexAt mt (P.visits i).base (P.visits i).selector (P.visits i).vertex (P.visits i).ends (P.visits i).supply := by
    have keep (j : ℕ) (hj : j < bankWidth n b h K s) :=
      congrArg Fin.val (bank i j hj)
    have lower : selectorWidth n K h ≤ bankWidth n b h K s := by unfold bankWidth supplyBase; omega
    refine ⟨fun j => (keep j.val (j.isLt.trans_le lower)).trans ((original.banks i).selector j),
      fun e attached j => (keep _ ((demandOffset_range e j).2.trans_le (Nat.le_add_right _ _))).trans ((original.banks i).demand e attached j),
      fun e incident j => (keep _ (supplyOffset_range (P.visits i).selector e j).2).trans ((original.banks i).supply e incident j)⟩
  have fit := original.fits
  have fit' : Frame.Fits P.frame (readings mt) w (pub 0).val := by
    refine ⟨fit.frameBefore,fit.triplesBefore,?_,fit.outputs,fit.room,?_,?_⟩
    · intro i hi j hj
      have a := triple ⟨i,hi⟩ 1 (by decide)
      have b := triple ⟨i,hi⟩ 2 (by decide)
      simpa only [Frame.recipeAddr,a,b] using fit.recipesBefore i hi j hj
    · intro k hk
      have positive : 0<P.frame.width := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp_all
      have i : k/P.frame.width < P.frame.count := (Nat.div_lt_iff_lt_mul positive).mpr hk
      have j := Nat.mod_lt k positive
      have split : k/P.frame.width * P.frame.width + k%P.frame.width=k := by rw [Nat.mul_comm]; exact Nat.div_add_mod ..
      let t : Fin P.frame.count := ⟨k/P.frame.width,i⟩
      have old := (P.visits t).generatedRef P.frame (readings mem) t.val original.recipe (original.triples t) j
      have new := (P.visits t).generatedRef P.frame (readings mt) t.val recipes (triples t) j
      have eq := new.trans old.symm
      change P.frame.refValue (readings mt) (k/P.frame.width*P.frame.width+k%P.frame.width) =
        P.frame.refValue (readings mem) (k/P.frame.width*P.frame.width+k%P.frame.width) at eq
      rw [split] at eq
      exact eq ▸ fit.digit k hk
    · intro i hi
      have a := triple ⟨i,hi⟩ 1 (by decide)
      have b := triple ⟨i,hi⟩ 2 (by decide)
      simpa only [a,b] using fit.slice i hi
  exact ⟨frame',fit',recipes,triples,banks,zero,one,original.below,
    (field 47 (by decide)).trans original.tableWord,(field 71 (by decide)).trans original.dstWord,
    deck,original.tableFit,original.separate,original.room⟩

/-- The same physical relocation with the finite scalar deck's framed one-hot entries. -/
theorem transfer_of_tables (original : Prepared P pub mem)
    (fields : ∀ j ∈ frameWords, mt ((pub 0).val+j)=mem ((pub 0).val+j))
    (records : ∀ j < 3*P.frame.count, mt (P.frame.triples+j)=mem (P.frame.triples+j))
    (bank : ∀ i, ∀ j < bankWidth n b h K s, mt ((P.visits i).base+j)=mem ((P.visits i).base+j))
    (recipes : P.frame.recipeAt (readings mt) n b h K s)
    (zero : (mt P.frame.zeroAddr).val=0) (one : (mt P.frame.oneAddr).val=1)
    (deck : ∀ k < 2^argumentWidth n b h K s, (mt (P.table+k)).val =
      idTable (selectorOrder n K h) (vertexOrder _) (fun e => CubeWord.encode (P.entry e)) k) : Prepared P pub mt :=
  word_transfer_of_tables P original fields records bank recipes zero one deck

omit [Fintype F] in
/-- Complete cube operands transfer across any native stage preserving their actual words. -/
theorem WordPrepared.transfer {id : TableEntry n b h K s → ℕ} (original : WordPrepared P id pub mem)
    (same : ∀ a, ReadAt P pub a → mt a=mem a) : WordPrepared P id pub mt := by
  apply word_transfer_of_tables P original (fun j h => same _ (.frame j h)) (fun j h => same _ (.triple j h))
    (fun i j h => same _ (.bank i j h))
  · obtain ⟨width,vertices,read⟩ := original.recipe
    refine ⟨width,vertices,fun u v j hj => ?_⟩
    let i : Fin (argumentWidth n b h K s) := ⟨j,(recipe_length u v b s) ▸ hj⟩
    have small : (CubeConstants.recipeIndex u v i).val < (CubeConstants.recipes n b h K s).length := by
      simpa only [CubeConstants.recipes,List.length_ofFn] using (CubeConstants.recipeIndex u v i).isLt
    have keep := congrArg Fin.val (same _ (.recipe _ small))
    have atWord := read u v j hj
    rw [vertices,width,Nat.add_assoc P.frame.recipes _ j] at atWord ⊢
    rw [CubeConstants.recipeIndex_val] at keep
    exact keep.trans atWord
  · exact (congrArg Fin.val (same _ .zero)).trans original.zero
  · exact (congrArg Fin.val (same _ .one)).trans original.one
  · exact fun k hk => (congrArg Fin.val (same _ (.value _ hk))).trans (original.deck k hk)


/-- Complete framed finite-field operands survive stages preserving their live words. -/
theorem Prepared.transfer (original : Prepared P pub mem) (same : ∀ a, ReadAt P pub a → mt a=mem a) :
    Prepared P pub mt := WordPrepared.transfer P original same

end FiniteEvaluator.CubePacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyCallReadback
section
/-! # Post-private-call readback of the cube and sparse tally words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem row_memory {s m es t mt} (run : Runs pub mac body s m es t mt) : mt=m := by
  obtain ⟨u,mu,_,_,_,owner,rest⟩ := Runs.seq_iff.mp run
  obtain ⟨v,mv,_,_,_,test,advance⟩ := Runs.seq_iff.mp rest
  have beginning := owner.memory_eq_of_storeFree (by decide)
  have end_ := advance.memory_eq_of_storeFree (by decide)
  obtain ⟨_,_,branch⟩ := eq_split test
  by_cases own : u 3=u 8
  · rw [ite_eq_left own] at branch
    obtain ⟨_,_,_,_,_,args,privateCall⟩ := Runs.seq_iff.mp branch
    exact end_.trans ((private_iff.mp privateCall).2.2.1.trans ((args.memory_eq_of_storeFree (by decide)).trans beginning))
  · rw [ite_eq_right own] at branch
    exact end_.trans ((branch.memory_eq_of_storeFree (by decide)).trans beginning)

/-- The private routine reads its burst interval. No successful cell dispatch path
writes the shared memory, including when a machine-word cursor happens to wrap. -/
theorem memory_after_owned_calls {s m es t mt} (run : Runs pub mac callOwnedCells s m es t mt) : mt=m := by
  obtain ⟨_,mu,_,_,_,prepare,loop⟩ := Runs.seq_iff.mp run
  have start : mu=m := prepare.memory_eq_of_storeFree (by decide)
  exact (loop.while_invariant 6 5 body (fun _ mm => mm=m)
    (fun held _ row => (row_memory row).trans held) rfl start).1

end RoutingISA.CellDispatch

namespace FiniteEvaluator.CubePacket

open VPVNP.BurstRAM RoutingISA

variable {n b h K s w : ℕ} {F : Type*} {P : Inputs n b h K s F}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank t : Bank w} {mem mt : Memory w} {es : List (TeamRAM.Event w)}

/-- The prepared real lookup frame, deck, owned vertex triples and local packet
banks survive all possible private choices and signs of the owned cell calls. -/
theorem Prepared.after_owned_calls [Fintype F] (prepared : Prepared P pub mem)
    (calls : Runs pub mac callOwnedCells bank mem es t mt) : Prepared P pub mt :=
  (CellDispatch.memory_after_owned_calls calls) ▸ prepared

/-- Each read word after the calls retains the value proved by the actual pre-call
prefix, independently of which cell paths returned. -/
theorem readAt_after_owned_calls {orig : Memory w} (reads : ∀ a,ReadAt P pub a → mem a=orig a)
    (calls : Runs pub mac callOwnedCells bank mem es t mt) : ∀ a,ReadAt P pub a → mt a=orig a :=
  (CellDispatch.memory_after_owned_calls calls) ▸ reads

end FiniteEvaluator.CubePacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCells
section
/-! # Chronological field contraction of a team's prepared sparse cells

The team prepares its real compact packets, validates the owned rows at opcode
zero, and reads the surviving bit-major reports at opcode one. The complete
signed-path sum of the first stage and the physical scalar product of the second
stage use the same native program, memory and clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Cells

open VPVNP.BurstRAM RoutingISA FieldProcessor TeamContraction TeamRAM
open TypedTaskBuilder FiniteScalarRounds FiniteScalarLibrary
open scoped BigOperators Classical

variable {w n : ℕ} {F : Type*} [Field F] [Fintype F]

/-- The two consecutive fixed code fragments of a finite team's cell evaluator. -/
def code := Code.seq TypedBatch.runCells FiniteScalarBatch.code

/-- The true shared scalar library and signed translator installed at this team. -/
noncomputable def library (F : Type*) [Field F] [Fintype F] (codec : Codec := .dense) :=
  combine F (CompactMachine.siteLibrary codec.driver)

/-- The signed routine carries its terminal sign and the scalar routine carries its
actual field result read from the report words. -/
noncomputable def terminals (F : Type*) [Field F] [Fintype F] (codec : Codec := .dense) :=
  returns F (CompactMachine.siteLibrary codec.driver) (fun _ => signedReturn)

/-- All data words and local field reports consumed at the stage boundary. -/
structure Inputs (F : Type*) [Fintype F] where
  /-- Shared frame, table and arena addresses. -/
  layout : Layout
  /-- Numerical public image used to enumerate owned cells. -/
  publicMem : ℕ → ℕ
  /-- Owned packet tasks with their bit-major scalar reports. -/
  rows : ℕ → FiniteScalarBatch.Row
  /-- Sparse validator inputs indexed by the global call row. -/
  cells : ℕ → CompactMachine.CellInput
  /-- Binary digit width of the count word for each owned row. -/
  digits : ℕ → ℕ
  /-- Bits actually supplied for each local field-element count. -/
  claim : (i : ℕ) → Index F → Fin (digits i) → Bool

variable (X : Inputs F)

/-- Number of owned rows. -/
def Inputs.count := X.layout.before X.publicMem X.layout.cells
/-- The physically supplied signed validator task at one row. -/
def Inputs.tasks (i : ℕ) := (X.rows i).task

/-- The physical assertions on a prepared shared-memory image, covering actual
sparse source intervals, reported field bits, ownership, word cap and private clock. -/
structure Prepared (pub : Arg → Word w) (mem : Memory w) (n : ℕ) (codec : Codec := .dense) : Prop where
  pointer : (pub 0).val=X.layout.frame
  fields : X.layout.Fields (readings mem)
  width : (mem (X.layout.frame+30)).val=w
  countWord : (mem (X.layout.frame+90)).val=X.count
  room : X.layout.Room X.publicMem w
  arenas : X.layout.Arenas X.publicMem w X.tasks
  control : X.layout.SourceRange X.layout.control 8
  tails : X.layout.SourceRange X.layout.tails X.layout.cells
  ids : ∀ i < X.count, (X.rows i).cell=globalCell X.layout X.publicMem i
  stored : ∀ i < X.count, (X.tasks i).Stored mem X.layout.tasks i
  data : ∀ i < X.count, (X.tasks i).cell.Stored mem
  bank : ∀ i < X.count, (X.tasks i).cell.external=(X.rows i).supplied++(X.rows i).claims
  tail : ∀ i < X.count, (mem (X.layout.tails+(X.rows i).cell)).val=(X.rows i).claims.length
  stream : ∀ i < X.count, (X.rows i).claims=FiniteScalarRounds.stream F (X.claim i)
  scalarClock : ∀ i < X.count, 2*X.digits i*Fintype.card F < CompactMachine.nativeClock n
  placed : TypedBatch.PlacedRows pub mem X.tasks X.count n (codec.physical X.cells)
  privateClock : ∀ i < (CellDispatch.Frame.ofMemory pub mem).count,
    (mem ((CellDispatch.Frame.ofMemory pub mem).address i)).val=(CellDispatch.Frame.ofMemory pub mem).team →
      codec.Valid w n (X.cells i) i

/-- Native upper bound for packet preparation and all actual signed cell calls. -/
def Inputs.validatorCost (pub : Arg → Word w) (mem : Memory w) :=
  let f := CellDispatch.Frame.ofMemory pub mem
  let after := TypedBatch.written mem X.tasks X.count
  (TypedBatch.loadDirectory.slots+TypedBatch.setup.slots+
    (∑ i ∈ Finset.range X.count, TypedBatch.rowCharge (fun j => (X.tasks j).cell.cost w) i)+1)+
    (17+7*f.count+4*(f.ownedRows after 0 f.count).length+∑ i ∈ Finset.range X.count, ((X.tasks i).cell.burst w).length)

/-- Native upper bound for physically packing and reading just the report tails. -/
def Inputs.scalarCost :=
  FiniteScalarBatch.setup.slots+1+(FiniteScalarBatch.locate.slots+CompactWrite.setup.slots+FiniteScalarCall.count.slots+6)*X.count +
    (CompactWrite.step.slots+3)*(∑ j ∈ Finset.range X.count, (X.rows j).claims.length)

/-- The complete true field-return list, in physical owned-cell order. -/
noncomputable def Inputs.outputs : List F :=
  (List.range X.count).map fun j => ∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (X.claim j i))

/-- The fixed team code on the actual allocated field/cell data yields a finite
dictionary of *all* native histories, with exactly the product of the real sparse
validator weights and the finite-field reports, including zero-weight paths. -/
theorem prepared_value_for (codec : Codec) (pub : Arg → Word w) (s : Bank w) (mem : Memory w) (n : ℕ) (h : Prepared X pub mem n codec) :
    let fuel := CompactMachine.nativeClock n
    let mac := TeamSiteEvents.macros (library F codec) fuel
    let f := CellDispatch.Frame.ofMemory pub mem
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ bits es, execute (code.program.fetch pub mac) ⟨0,s⟩ mem bits = some es ↔ es∈paths ∧ es.map TeamRAM.Event.choices=bits) ∧
      (∀ es ∈ paths, Within (X.validatorCost pub mem+X.scalarCost) (TeamScales.width n (1/2)) (n^25) es) ∧
      (∑ es ∈ paths, weight pub (library F codec) (terminals F codec) fuel code s es) =
        ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod := by
  intro fuel mac f
  let after := TypedBatch.written mem X.tasks X.count
  have ff : f = ⟨X.layout.team,X.layout.calls,X.layout.cells⟩ := by
    have fo := h.fields.outer
    change readings mem X.layout.frame = _ ∧ _ at fo
    change CellDispatch.Frame.mk _ _ _ = _
    rw [h.pointer]
    exact (congrArg (fun t => CellDispatch.Frame.mk t _ _) fo.1).trans (congrArg₂ (CellDispatch.Frame.mk _) fo.2.2.1 fo.2.2.2.1)
  have froom : f.base+3*f.count ≤ 2^w := by rw [ff]; exact h.room.calls.le
  have fits : (pub 0).val+90 < 2^w := by rw [h.pointer]; have := h.room.frame; omega
  have table : (mem ((pub 0).val+89)).val = X.layout.tasks := h.pointer ▸ h.fields.outer.2.2.2.2.2.2.1
  have width : (mem ((pub 0).val+30)).val = w := h.pointer ▸ h.width
  have len : (mem ((pub 0).val+90)).val = X.count := h.pointer ▸ h.countWord
  have space : X.layout.tasks+7*X.count ≤ 2^w :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (X.layout.before_le X.publicMem X.layout.cells)) _).trans h.room.tasks.le
  have alloc := allocated X.layout X.publicMem h.room h.arenas
  have ctrl := control X.layout X.publicMem h.room h.arenas h.pointer ff
  have rooms (i : ℕ) (hi : i<X.count) : (X.tasks i).callRow+2 < 2^w ∧ (X.tasks i).cell.Room w := by
    constructor
    · rw [(h.arenas.starts i hi).1,Layout.call]
      have one := (global_spec X.layout X.publicMem hi).1
      have total := h.room.calls
      omega
    · exact task_room X.layout X.publicMem h.room h.arenas hi
  obtain ⟨pre,t,prep,cost,accept,bound,ival⟩ := codec.team_value pub s mem X.tasks X.cells mac
    fits width table len space alloc (fun i hi => ⟨h.stored i hi,h.data i hi⟩) rooms ctrl h.placed froom h.privateClock
  have install : CompactMachine.install codec.driver n mac = mac := install_combined F codec.driver n
  rw [install] at prep accept
  let old := CompactBatch.preparedHistories pre f pub after (CompactMachine.choices codec.driver n)
  have admit (es) : es∈old ↔ ∃ z mz, Runs pub mac TypedBatch.runCells s mem es z mz := by
    constructor
    · intro yes
      have run := (accept (es.map TeamRAM.Event.choices) es).mpr ⟨yes,rfl⟩
      exact ((Code.execute_iff_runs (by decide : TypedBatch.runCells.withoutAccept=true)).mp run).1
    · rintro ⟨z,mz,r⟩
      exact ((accept _ es).mp r.execute).1
  have budget (es) (yes : es ∈ old) : Within (X.validatorCost pub mem) (TeamScales.width n (1/2)) (n^25) es := by
    have small := bound es yes
    exact ⟨small.cost.trans (Nat.add_le_add_right cost _),small.length,small.choices⟩
  have decompose {es z mz} (r : Runs pub mac TypedBatch.runCells s mem es z mz) :
      ∃ fs, Runs pub mac callOwnedCells t after fs z mz := by
    obtain ⟨v,mv,xs,ys,_,first,second⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic (by decide : TypedBatch.entry.deterministic=true) first
    exact ⟨ys,second⟩
  have same {es z mz gs v mv} (r : Runs pub mac TypedBatch.runCells s mem es z mz) (q : Runs pub mac TypedBatch.runCells s mem gs v mv) : z=v ∧ mz=mv := by
    obtain ⟨_,first⟩ := decompose r
    obtain ⟨_,second⟩ := decompose q
    exact CellDispatch.same_post first second
  have suffix {es z mz} (r : Runs pub mac TypedBatch.runCells s mem es z mz) :
      ∃ gs v mv, Runs pub mac FiniteScalarBatch.code z mz gs v mv ∧ Within X.scalarCost (TeamScales.width n (1/2)) (n^25) gs ∧
        weight pub (library F codec) (terminals F codec) fuel FiniteScalarBatch.code z gs = X.outputs.prod ∧
        ∀ fs u mu, Runs pub mac FiniteScalarBatch.code z mz fs u mu → fs=gs := by
    obtain ⟨_,dispatch⟩ := decompose r
    have preserved : CellDispatch.Frame.ofMemory pub after = f := ctrl.survives.1
    have sp : (CellDispatch.Frame.ofMemory pub after).base+3*(CellDispatch.Frame.ofMemory pub after).count ≤ 2^w := by rw [preserved]; exact froom
    obtain ⟨_,_,_,_,_,rfl⟩ := CellDispatch.directory_decode (by omega) sp dispatch
    obtain ⟨gs,v,run,small,_,reads,clean,unique⟩ := FiniteScalarBatch.prepared_field F (CompactMachine.siteLibrary codec.driver)
      (fun _ => signedReturn) pub z mem X.layout X.publicMem X.rows X.digits X.claim h.pointer h.fields h.width h.countWord h.room
      h.arenas h.control h.tails h.ids h.stored h.data h.bank h.tail h.stream h.scalarClock h.placed.cap
    refine ⟨gs,v,_,run,small,?_,fun fs u mu q => (unique fs u mu q).1⟩
    apply scalar_weight pub _ _ _ run X.outputs _ (fun e he => (clean e he).2)
    simpa only [Inputs.outputs,Inputs.count,List.map_map,Function.comp_def] using reads
  obtain ⟨paths,passes,limits,val⟩ := continue_histories pub (library F codec) (terminals F codec) fuel TypedBatch.runCells FiniteScalarBatch.code s mem old
    (X.validatorCost pub mem) X.scalarCost (TeamScales.width n (1/2)) (n^25) X.outputs.prod admit budget same suffix
  refine ⟨paths,?_,limits,?_⟩
  · intro bits es
    exact (Code.execute_iff_runs (by decide : code.withoutAccept=true)).trans (and_congr_left fun _ => (passes es).symm)
  · unfold code
    rw [val]
    apply congrArg (· * X.outputs.prod)
    calc
      _ = ∑ es ∈ old, ((pathWeight es : ℤ) : F) := by
        apply Finset.sum_congr rfl
        intro es he
        obtain ⟨_,_,r⟩ := (admit es).mp he
        exact old_weight pub (CompactMachine.siteLibrary codec.driver) fuel r (by decide)
      _ = ((∑ es ∈ old, pathWeight es : ℤ) : F) := by simp only [Int.cast_sum]
      _ = _ := congrArg (fun z : ℤ => (z:F)) ival

/-- The contiguous-format specialization of the complete chronological field stage. -/
theorem prepared_value (pub : Arg → Word w) (s : Bank w) (mem : Memory w) (n : ℕ) (h : Prepared X pub mem n) :
    let fuel := CompactMachine.nativeClock n
    let mac := TeamSiteEvents.macros (library F) fuel
    let f := CellDispatch.Frame.ofMemory pub mem
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ bits es, execute (code.program.fetch pub mac) ⟨0,s⟩ mem bits = some es ↔ es∈paths ∧ es.map TeamRAM.Event.choices=bits) ∧
      (∀ es ∈ paths, Within (X.validatorCost pub mem+X.scalarCost) (TeamScales.width n (1/2)) (n^25) es) ∧
      (∑ es ∈ paths, weight pub (library F) (terminals F) fuel code s es) =
        ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod :=
  prepared_value_for X .dense pub s mem n h

end FiniteEvaluator.Cells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCellsPost
section
/-! # Shared state after the finite-field cell stage

The signed validator may admit several private branch strings. Every
returning cell stage leaves the same register bank and the same pair of
chronologically written memory images, so its continuation can read the
original scalar column and frame in their allocated regions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Cells

open VPVNP.BurstRAM RoutingISA TypedTaskBuilder

variable {w n : ℕ} {F : Type*} [Fintype F]
variable (X : Inputs F) {pub : Arg → Word w} {m : Memory w}

/-- Exact memory image of the signed packet stores followed by the scalar stores. -/
def Inputs.post (mem : Memory w) : Memory w :=
  FiniteScalarBatch.written (TypedBatch.written mem X.tasks X.count) X.rows X.count

/-- Both writes preserve all words below the scratch arena and outside the published call table. -/
theorem post_outside {codec : Codec} (h : Prepared X pub m n codec) {a : ℕ} (below : a<X.layout.scratch)
    (apart : a<X.layout.calls ∨ X.layout.calls+3*X.layout.cells≤a) : X.post m a=m a := by
  unfold Inputs.post
  rw [FiniteScalarBatch.written_below _ _ _ _ (fun j hj => by
    have start := (h.arenas.starts j hj).2.1
    change (X.rows j).task.cell.scratchBase = _ at start
    omega)]
  exact TypedBatch.preserve m X.tasks (i:=0) (Nat.zero_le _) a
    (fun j _ hj => TypedTaskBuilder.below X.layout X.publicMem h.arenas hj below apart)

/-- Any word in a protected source column survives the entire stage. -/
theorem post_source {codec : Codec} (h : Prepared X pub m n codec) {base len i : ℕ}
    (range : X.layout.SourceRange base len) (hi : i<len) : X.post m (base+i)=m (base+i) :=
  post_outside X h (by have := range.end_le; omega) (by rcases range.calls with hl|hr <;> omega)

/-- Every word of the 112-word frame survives the entire stage. -/
theorem post_frame {codec : Codec} (h : Prepared X pub m n codec) {i : ℕ} (hi : i<112) :
    X.post m ((pub 0).val+i)=m ((pub 0).val+i) := by
  rw [h.pointer]
  exact post_outside X h (by have := h.arenas.calls; have := h.room.outputs.1; omega)
    (.inl (by have := h.room.outputs.1; omega))

/-- Erasing only the private events exposes the common terminal registers and memory
of any two actual returning runs, even with different private signs and tapes. -/
theorem same_post {mac : TeamOpcode.Macros w 8} {s es t mt fs z mz}
    (left : Runs pub mac code s m es t mt) (right : Runs pub mac code s m fs z mz) : t=z ∧ mt=mz := by
  obtain ⟨_,a⟩ := left.eraseCalls
  obtain ⟨_,b⟩ := right.eraseCalls
  exact (a.unique_of_deterministic (by decide) b).2

/-- On every returning branch, the literal validator and scalar opcodes perform
exactly the specified chronological writes to the live shared memory. -/
theorem post_memory_for [Field F] (codec : Codec) (h : Prepared X pub m n codec) {s es z mz}
    (r : Runs pub (TeamSiteEvents.macros (library F codec) (CompactMachine.nativeClock n)) code s m es z mz) :
    mz=X.post m := by
  let mac := TeamSiteEvents.macros (w:=w) (library F codec) (CompactMachine.nativeClock n)
  let after := TypedBatch.written m X.tasks X.count
  have frameFit : (pub 0).val+90 < 2^w := by rw [h.pointer]; have := h.room.frame; omega
  have source : (m ((pub 0).val+89)).val = X.layout.tasks := h.pointer ▸ h.fields.outer.2.2.2.2.2.2.1
  have space : X.layout.tasks+7*X.count ≤ 2^w := by
    have count := X.layout.before_le X.publicMem X.layout.cells
    have bound := h.room.tasks
    unfold Inputs.count
    omega
  have rooms (i : ℕ) (hi : i<X.count) : (X.tasks i).callRow+2 < 2^w ∧ (X.tasks i).cell.Room w := by
    refine ⟨?_,task_room X.layout X.publicMem h.room h.arenas hi⟩
    rw [(h.arenas.starts i hi).1,Layout.call]
    have one := (global_spec X.layout X.publicMem hi).1
    have bound := h.room.calls
    omega
  obtain ⟨_,t,entry,_,_⟩ := TypedBatch.entry_run pub mac s m X.tasks frameFit (h.pointer ▸ h.width)
    source (h.pointer ▸ h.countWord) space (allocated X.layout X.publicMem h.room h.arenas)
    (fun i hi => ⟨h.stored i hi,h.data i hi⟩) rooms
  obtain ⟨v,mv,_,_,_,first,last⟩ := Runs.seq_iff.mp r
  obtain ⟨u,mu,_,_,_,head,dispatch⟩ := Runs.seq_iff.mp first
  obtain ⟨_,rfl,rfl⟩ := entry.unique_of_deterministic (by decide) head
  have frame : CellDispatch.Frame.ofMemory pub m = ⟨X.layout.team,X.layout.calls,X.layout.cells⟩ := by
    have f := h.fields.outer
    change CellDispatch.Frame.mk _ _ _ = _
    rw [h.pointer]
    exact (congrArg (fun t => CellDispatch.Frame.mk t _ _) f.1).trans
      (congrArg₂ (CellDispatch.Frame.mk _) f.2.2.1 f.2.2.2.1)
  have saved := (control X.layout X.publicMem h.room h.arenas h.pointer frame).survives.1
  have capacity : (CellDispatch.Frame.ofMemory pub after).base+3*(CellDispatch.Frame.ofMemory pub after).count ≤ 2^w := by
    rw [show CellDispatch.Frame.ofMemory pub after = _ from saved,frame]
    exact h.room.calls.le
  obtain ⟨_,_,_,_,_,rfl⟩ := CellDispatch.directory_decode (by omega) capacity dispatch
  obtain ⟨_,_,_,_,_,_,_,only⟩ := FiniteScalarBatch.prepared_field F (CompactMachine.siteLibrary codec.driver)
    (fun _ => signedReturn) pub v m X.layout X.publicMem X.rows X.digits X.claim h.pointer
    h.fields h.width h.countWord h.room h.arenas h.control h.tails h.ids h.stored h.data h.bank h.tail h.stream
    h.scalarClock h.placed.cap
  exact (only _ _ _ last).2.2

/-- The dense private input returns the same chronological packet and scalar stores. -/
theorem post_memory [Field F] (h : Prepared X pub m n) {s es z mz}
    (r : Runs pub (TeamSiteEvents.macros (library F) (CompactMachine.nativeClock n)) code s m es z mz) :
    mz=X.post m :=
  post_memory_for X .dense h r

end FiniteEvaluator.Cells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCellsNative
section
/-! # The bounded field path sum of a prepared cell evaluator

The continuation starts in its real post-broadcast memory. Its clock excludes
the wide startup, broadcast, and the two selector instructions. The finite
dictionary counts every returning path of the code, including zero field weights.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins TeamContraction FiniteDiagonal
open scoped BigOperators Classical
open private Fork Fork.bit Fork.event forkSpelling from OAI.Computability.BorderVNP.FiniteEvaluatorLink

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]
variable (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)

/-- The field path sum on an arbitrary incoming RAM image, at its actual three
resource limits. Every field return is read from the fetched private opcode. -/
noncomputable def boundedWeight (c : Code) (s : Bank w) (mem : Memory w) (ticks burst clock : ℕ) : F :=
  letI := Fintype.ofFinite (Evaluator.BoundedReturns c pub (TeamSiteEvents.macros lib fuel) s mem ticks burst clock)
  ∑ z : Evaluator.BoundedReturns c pub (TeamSiteEvents.macros lib fuel) s mem ticks burst clock, weight pub lib ret fuel c s z.val.val.1

/-- An exact finite history dictionary reindexes the true bounded path sum when
every one of its histories fits all three charged cutoffs. -/
theorem boundedWeight_eq_history_sum {c : Code} {s : Bank w} {mem : Memory w} {ticks burst clock : ℕ}
    (paths : Finset (List (TeamRAM.Event w))) (falls : c.withoutAccept = true)
    (accept : ∀ bs es, TeamRAM.execute (c.program.fetch pub (TeamSiteEvents.macros lib fuel)) ⟨0,s⟩ mem bs = some es ↔
      es ∈ paths ∧ es.map TeamRAM.Event.choices = bs)
    (limits : ∀ es ∈ paths, Within ticks burst clock es) :
    boundedWeight pub lib ret fuel c s mem ticks burst clock = ∑ es ∈ paths, weight pub lib ret fuel c s es := by
  let mac : TeamOpcode.Macros w 8 := TeamSiteEvents.macros lib fuel
  let Z := Evaluator.BoundedReturns c pub mac s mem ticks burst clock
  let := Fintype.ofFinite Z
  let events (z : Z) : ↥paths := ⟨z.val.val.1,((accept _ _).mp z.val.property.execute).1⟩
  have bij : Function.Bijective events := by
    constructor
    · intro x y e
      have eq := congrArg Subtype.val e
      obtain ⟨es,t,mt⟩ := x.val.property.eq_of_shared_events y.val.property (congrArg (· ++ []) eq)
      exact Subtype.ext (Subtype.ext (Prod.ext es (Prod.ext t mt)))
    · intro es
      obtain ⟨⟨t,mt,run⟩,_⟩ := (Code.execute_iff_runs falls).mp ((accept _ _).mpr ⟨es.property,rfl⟩)
      exact ⟨⟨⟨(es.val,t,mt),run⟩,limits _ es.property⟩,rfl⟩
  let E := Equiv.ofBijective events bij
  exact (E.sum_comp fun es => weight pub lib ret fuel c s es.val).trans (Finset.sum_coe_sort ..)

private theorem weight_one {c s mem es z mz} (run : Runs pub (TeamSiteEvents.macros lib fuel) c s mem es z mz)
    (det : c.deterministic = true) (unsigned : c.unsigned = true) : weight pub lib ret fuel c s es = 1 :=
  pathProduct_ordinary_positive _ _ _ _ _ _ _ (TeamRAM.execute_spec run.execute).1
    (ordinary_of_deterministic run det) (fun e he => (run.unsigned_events unsigned e he).2)

private theorem weight_right {yes no : Code} {x y : Reg} {s mem es z mz}
    (h : s x ≠ s y) (run : Runs pub (TeamSiteEvents.macros lib fuel) no s mem es z mz) :
    weight pub lib ret fuel (.ifEq x y yes no) s (tick w::es) = weight pub lib ret fuel no s es := by
  let c := Code.ifEq x y yes no
  obtain ⟨xs,hx⟩ := spelling run
  have cond : Fork.bit s (Fork.eq x y) = false := by simp [Fork.bit,h]
  have branch := forkSpelling (Fork.eq x y) yes no (s := s) (by simpa only [cond, Bool.false_eq_true,ite_false] using hx)
  have marked := branch.linked c (label c) 0 c.slots (selfContains c)
  have body := hx.linked no (label no) 0 no.slots (selfContains no)
  have first (a : Code) : label a 0 = 0 := by ext; simp [label]
  rw [first] at marked body
  simp only [Fork.event] at marked
  have full : Runs pub (TeamSiteEvents.macros lib fuel) c s mem (tick w::es) z mz := Runs.ifEq (by simpa only [h,ite_false] using run)
  change FieldProcessor.pathProduct c.program _ _ _ _ _ _ = FieldProcessor.pathProduct no.program _ _ _ _ _ _
  rw [trace_value lib ret fuel (DiagonalResidueRAM.at_last full),trace_value lib ret fuel (DiagonalResidueRAM.at_last run),marked,body]
  simp [value,tick,TeamRAM.Sign.value]

private theorem selector_weight (f : BroadcastFrame) {c s mem es z mz} (stable : f.Stable (readings s))
    (positive : (mem f.dst).val ≠ 0)
    (body : Runs pub (TeamSiteEvents.macros lib fuel) c (Function.update s 10 (mem f.dst)) mem es z mz) :
    weight pub lib ret fuel (Evaluator.select c) s (Evaluator.dispatchEvents f mem es) =
      weight pub lib ret fuel c (Function.update s 10 (mem f.dst)) es := by
  let b := Function.update s 10 (mem f.dst)
  have guard : b 10 ≠ b 0 := by
    intro e
    have h := congrArg Fin.val e
    simp only [b,Function.update_self,Function.update_of_ne (by decide : (0 : Reg) ≠ 10)] at h
    exact positive (h.trans stable.1)
  have load := Runs.load pub (TeamSiteEvents.macros lib fuel) 10 9 s mem
  rw [show (s 9).val = f.dst from stable.2.2.2.2.2.2.2.2.2.1] at load
  have branch : Runs pub (TeamSiteEvents.macros lib fuel) (.ifEq 10 0 Evaluator.unit c) b mem (tick w::es) z mz :=
    Runs.ifEq (by simpa only [guard,ite_false] using body)
  exact (weight_seq pub lib ret fuel load branch).trans (by
    rw [weight_one pub lib ret fuel load rfl rfl,one_mul,weight_right pub lib ret fuel guard body])

/-- Bijection between the true field-weighted wide-boot paths and the bounded
body returns on the positive branch. It preserves the chronological tape after
the fixed prefix, and reads every field return at its relocated opcode. -/
theorem positive_weightedBodyEquiv (c : Code) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (s : Bank w) {pre post after hs b mb} (startup : Runs pub (TeamSiteEvents.macros lib fuel) wideStartup s
      (Evaluator.processorMemory fields w) pre post after)
    (header : Runs pub (TeamSiteEvents.macros lib fuel) readBroadcast post after hs b mb)
    (stable : f.Stable (readings b)) (positive : (mb f.dst).val ≠ 0) (falls : c.withoutAccept = true)
    (ticks burst clock : ℕ) (fit : pre.length+hs.length+2 ≤ ticks) :
    let M := Evaluator.processorMachine (dispatchTable wideStartup c) pub (TeamSiteEvents.macros lib fuel) s fields
    ∃ E : Evaluator.BoundedReturns c pub (TeamSiteEvents.macros lib fuel) (Function.update b 10 (mb f.dst)) mb
        (ticks-(pre.length+hs.length+2)) burst clock ≃ NativePath M ticks burst clock,
      ∀ x, (E x).val = Evaluator.dispatchPrefix f mb pre hs ++ x.val.val.1 ∧
        weight pub lib ret fuel (dispatchTable wideStartup c) s (E x).val =
          weight pub lib ret fuel c (Function.update b 10 (mb f.dst)) x.val.val.1 := by
  intro M
  obtain ⟨E,events⟩ := charged_positiveBodyEquiv fields f startup header stable positive falls ticks burst clock fit
  refine ⟨E,fun x => ⟨events x,?_⟩⟩
  have body := x.val.property
  have branch : Runs pub (TeamSiteEvents.macros lib fuel) (Evaluator.select c) b mb
      (Evaluator.dispatchEvents f mb x.val.val.1) x.val.val.2.1 x.val.val.2.2 :=
    (Evaluator.select_iff f c b mb stable).mpr ⟨_,rfl,by simpa only [positive,ite_false] using body⟩
  have path := events x
  rw [path]
  have rearrange : Evaluator.dispatchPrefix f mb pre hs ++ x.val.val.1 = pre ++ (hs ++ Evaluator.dispatchEvents f mb x.val.val.1) := by
    simp [Evaluator.dispatchPrefix,Evaluator.dispatchEvents,List.append_assoc]
  rw [rearrange,dispatchTable,weight_seq pub lib ret fuel startup (header.seq branch),weight_seq pub lib ret fuel header branch,
    weight_one pub lib ret fuel startup (by decide) (by decide),weight_one pub lib ret fuel header (by decide) (by decide),one_mul,one_mul]
  exact selector_weight pub lib ret fuel f stable positive body

/-- On the positive tag, the actual wide-boot table and its bounded continuation
have identical field sums. The remaining clock subtracts precisely the two
real prefix lengths and two dispatch instructions. -/
theorem positive_native_sum (c : Code) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (s : Bank w) {pre post after hs b mb} (startup : Runs pub (TeamSiteEvents.macros lib fuel) wideStartup s
      (Evaluator.processorMemory fields w) pre post after)
    (header : Runs pub (TeamSiteEvents.macros lib fuel) readBroadcast post after hs b mb)
    (stable : f.Stable (readings b)) (positive : (mb f.dst).val ≠ 0) (falls : c.withoutAccept = true)
    (ticks burst clock : ℕ) (fit : pre.length+hs.length+2 ≤ ticks) :
    let M := Evaluator.processorMachine (dispatchTable wideStartup c) pub (TeamSiteEvents.macros lib fuel) s fields
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    (∑ p : NativePath M ticks burst clock, weight pub lib ret fuel (dispatchTable wideStartup c) s p.val) =
      boundedWeight pub lib ret fuel c (Function.update b 10 (mb f.dst)) mb (ticks-(pre.length+hs.length+2)) burst clock := by
  intro M
  let := Fintype.ofFinite (NativePath M ticks burst clock)
  let := Fintype.ofFinite (Evaluator.BoundedReturns c pub (TeamSiteEvents.macros lib fuel) (Function.update b 10 (mb f.dst))
    mb (ticks-(pre.length+hs.length+2)) burst clock)
  obtain ⟨E,events⟩ := positive_weightedBodyEquiv pub lib ret fuel c fields f s startup header stable positive falls ticks burst clock fit
  unfold boundedWeight
  rw [← E.sum_comp (fun z => weight pub lib ret fuel (dispatchTable wideStartup c) s z.val)]
  apply Finset.sum_congr rfl
  intro x _
  exact (events x).2

namespace Cells

variable [Fintype F] (X : Inputs F)

/-- A prepared field-cell image evaluates its actual sparse validators and reports
in the bounded-return model on that memory. No initialized-header assumption is
needed for this continuation. -/
theorem bounded_prepared (s : Bank w) (mem : Memory w) (n ticks burst clock : ℕ)
    (h : Prepared X pub mem n) (time : X.validatorCost pub mem + X.scalarCost ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let f := CellDispatch.Frame.ofMemory pub mem
    boundedWeight pub (library F) (terminals F) (CompactMachine.nativeClock n) code s mem ticks burst clock =
      ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod := by
  obtain ⟨paths,accept,limits,val⟩ := prepared_value X pub s mem n h
  apply Eq.trans (boundedWeight_eq_history_sum pub _ _ _ paths (by decide) accept _) val
  intro es he
  have q := limits es he
  exact ⟨q.cost.trans time,fun e hh => (q.length e hh).trans words,fun e hh => (q.choices e hh).trans choices⟩

/-- The full bounded field sum of wide startup, positive-tag dispatch and the
prepared cell evaluator. Both scalar and signed opcodes execute in the physical
program after loading the broadcast word. -/
theorem wide_prepared (n : ℕ) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (s : Bank w) {pre post after hs b mb}
    (startup : Runs pub (TeamSiteEvents.macros (library F) (CompactMachine.nativeClock n)) wideStartup s
      (Evaluator.processorMemory fields w) pre post after)
    (header : Runs pub (TeamSiteEvents.macros (library F) (CompactMachine.nativeClock n)) readBroadcast post after hs b mb)
    (stable : f.Stable (readings b)) (positive : (mb f.dst).val ≠ 0)
    (ticks burst clock : ℕ) (h : Prepared X pub mb n)
    (time : pre.length+hs.length+2 + (X.validatorCost pub mb+X.scalarCost) ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let M := Evaluator.processorMachine (dispatchTable wideStartup code) pub
      (TeamSiteEvents.macros (library F) (CompactMachine.nativeClock n)) s fields
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    let d := CellDispatch.Frame.ofMemory pub mb
    (∑ p : NativePath M ticks burst clock,
      weight pub (library F) (terminals F) (CompactMachine.nativeClock n) (dispatchTable wideStartup code) s p.val) =
      ((((d.ownedRows mb 0 d.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod :=
  (positive_native_sum pub _ _ _ code fields f s startup header stable positive (by decide) _ _ _ (by omega)).trans
    (bounded_prepared pub X _ mb n _ _ _ h (by omega) words choices)

end Cells
end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubePost
section
/-! # The cube evaluator on the actual memory left by the cell routines

The cell argument writer, signed validators, and finite scalar packer preserve
the allocated input regions of the cube lookup. In particular, the bounds for
dynamic recipe addresses and resolved input references hold in the final
memory, where the next native instructions execute.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TypedTaskBuilder BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {F : Type*} [Fintype F] {n b h K s w N : ℕ}
variable {pub : Arg → Word w} {mem : Memory w}
variable (X : Cells.Inputs F) {codec : Cells.Codec} (hc : Cells.Prepared X pub mem N codec)

namespace CubePacket

variable (P : Inputs n b h K s F)

include hc in
/-- Transport the protected live frame, triple stream and owned packet banks once
the scalar/recipe deck has been located in the actual post-cell memory. -/
private theorem post_of_tables (original : Prepared P pub mem)
    (tripleRange : X.layout.SourceRange P.frame.triples (3*P.frame.count))
    (bankRange : ∀ i, X.layout.SourceRange (P.visits i).base (bankWidth n b h K s))
    (recipes : P.frame.recipeAt (readings (X.post mem)) n b h K s)
    (zero : ((X.post mem) P.frame.zeroAddr).val=0) (one : ((X.post mem) P.frame.oneAddr).val=1)
    (deck : ∀ k < 2^argumentWidth n b h K s, ((X.post mem) (P.table+k)).val =
      idTable (selectorOrder n K h) (vertexOrder _) (fun e => CubeWord.encode (P.entry e)) k) :
    Prepared P pub (X.post mem) := by
  apply transfer_of_tables P original _ (fun j hj => Cells.post_source X hc tripleRange hj)
    (fun i j hj => Cells.post_source X hc (bankRange i) hj) recipes zero one deck
  intro j hj
  apply Cells.post_frame X hc
  simp [frameWords] at hj
  omega

/-- A scalar deck may use separate allocated intervals for its two literals,
fixed recipe table and finite-field value table. -/
structure Sources (l : Layout) : Prop where
  /-- Memory word containing literal zero. -/
  zero : l.SourceRange P.frame.zeroAddr 1
  /-- Memory word containing literal one. -/
  one : l.SourceRange P.frame.oneAddr 1
  /-- Row-major fixed address recipes. -/
  recipes : l.SourceRange P.frame.recipes (CubeConstants.recipes n b h K s).length
  /-- Scalar table indexed by the generated bits. -/
  values : l.SourceRange P.table (2^argumentWidth n b h K s)
  /-- The runtime triples of all owned vertices. -/
  triples : l.SourceRange P.frame.triples (3*P.frame.count)
  /-- Physical selector, demand and incident supply words for each owned visit. -/
  banks : ∀ i, l.SourceRange (P.visits i).base (bankWidth n b h K s)

include hc in
/-- The original cube inputs survive the entire cell stage on their allocated
intervals, including every computed address read by the native lookup. -/
theorem Prepared.post (original : Prepared P pub mem) (sources : Sources P X.layout) :
    Prepared P pub (X.post mem) := by
  apply original.transfer P
  intro a h
  cases h with
  | frame j needed =>
    apply Cells.post_frame X hc
    simp [frameWords] at needed
    omega
  | zero => exact Cells.post_source X hc sources.zero (i:=0) (by decide)
  | one => exact Cells.post_source X hc sources.one (i:=0) (by decide)
  | recipe j bound => exact Cells.post_source X hc sources.recipes bound
  | value j bound => exact Cells.post_source X hc sources.values bound
  | triple j bound => exact Cells.post_source X hc sources.triples bound
  | bank i j bound => exact Cells.post_source X hc (sources.banks i) bound

end CubePacket

namespace CubeDeck

variable (table : TableEntry n b h K s → F) (f : Frame) (fresh : ℕ)
variable (visits : Fin f.count → Visit n b h K s) (dst demand : ℕ)

local notation "packet" => inputs table f fresh visits dst demand
local notation "stop" => CubeConstants.arenaEnd fresh (entry table)

include hc in
/-- For the assembled native initializer there is just one common protected deck.
The runtime triples and the routed packet bits each remain in their original
source regions when the succeeding evaluator reads them. -/
theorem prepared_post (original : CubePacket.Prepared packet pub mem)
    (deckRange : X.layout.SourceRange fresh (stop-fresh))
    (tripleRange : X.layout.SourceRange f.triples (3*f.count))
    (bankRange : ∀ i, X.layout.SourceRange (visits i).base (bankWidth n b h K s)) :
    CubePacket.Prepared packet pub (X.post mem) := by
  have deck : At table f fresh (readings mem) := ⟨original.recipe,original.deck,original.zero,original.one⟩
  have retained := At.preserve table f fresh deck f (mem':=readings (X.post mem)) (fun a lo hi => by
    have eq : fresh+(a-fresh)=a := by omega
    have word := Cells.post_source X hc deckRange (i:=a-fresh) (by omega)
    rw [eq] at word
    exact congrArg Fin.val word)
  exact CubePacket.post_of_tables X hc packet original tripleRange bankRange retained.recipe retained.zero retained.one retained.words

end CubeDeck
end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCellsCube
section
/-! # The complete local field multiplier of the positive diagonal branch

The actual finite sparse validator, its scalar readback, and the cube vertex
lookup share one native program and one chronological memory. The packet
lookup consumes the independently supplied cube vertex inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CellsCube

open VPVNP.BurstRAM RoutingISA FieldProcessor TeamContraction TeamRAM
open scoped BigOperators Classical

variable {w dim b h K s : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Actual local positive-branch multiplication after routing and field report preparation. -/
def code : Code := .seq Cells.code CubePacket.code

/-- The additional single-word scalar input and its private clock fit uniformly
at large lengths, also at one processor. The field deck is fixed before the length. -/
theorem eventually_cube_width (F : Type*) [Fintype F] :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r w : ℕ, 1≤r → TeamScales.logWidth r n ≤ w →
      2*Fintype.card F < w ∧ 2*Fintype.card F < CompactMachine.nativeClock n ∧ 1 ≤ TeamScales.width n (1/2) := by
  filter_upwards [Filter.eventually_ge_atTop (2^(2*Fintype.card F):ℕ),Filter.eventually_ge_atTop (2*Fintype.card F+1:ℕ),Filter.eventually_ge_atTop (1:ℕ)] with n hp hn npos
  intro r w hr hw
  have log : Nat.clog 2 (n+1) ≤ TeamScales.logWidth r n := (GeometryAdviceRate.indexWidths hr npos).2.1
  have enough : 2*Fintype.card F < Nat.clog 2 (n+1) := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
  have pow : n ≤ n^25 := Nat.le_self_pow (by decide : 25≠0) n
  have rn : 1 ≤ (n:ℝ) := by exact_mod_cast npos
  refine ⟨enough.trans_le (log.trans hw),?_,?_⟩
  · unfold CompactMachine.nativeClock; omega
  · exact (Nat.le_floor_iff (by positivity : 0 ≤ (n:ℝ)^(1/2:ℝ))).mpr (by simpa using Real.one_le_rpow rn (by norm_num : (0:ℝ) ≤ 1/2))

variable (X : Cells.Inputs F) (Y : CubePacket.Inputs dim b h K s F)

/-- All native path weights of the linked field team, summed on their real
incoming memory and within the measured local time and burst bounds. The cube
reads its actual visit arrays from the memory left by the signed validators and
field report packs. -/
theorem prepared_value_for (codec : Cells.Codec) (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (n : ℕ)
    (cells : Cells.Prepared X pub mem n codec) (cube : CubePacket.Prepared Y pub (X.post mem))
    (wide : 2*Fintype.card F<w) (clock : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2)) :
    let fuel := CompactMachine.nativeClock n
    let lib := Cells.library F codec
    let mac := TeamSiteEvents.macros lib fuel
    let f := CellDispatch.Frame.ofMemory pub mem
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ bs es, execute (code.program.fetch pub mac) ⟨0,bank⟩ mem bs = some es ↔ es∈paths ∧ es.map TeamRAM.Event.choices=bs) ∧
      (∀ es ∈ paths, Within (X.validatorCost pub mem+X.scalarCost+Y.cost) (TeamScales.width n (1/2)) (n^25) es) ∧
      (∑ es ∈ paths, weight pub lib (Cells.terminals F codec) fuel code bank es) =
        ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i := by
  intro fuel lib mac f
  obtain ⟨initial,accept,cost,val⟩ := Cells.prepared_value_for X codec pub bank mem n cells
  have admit (es) : es∈initial ↔ ∃ z mz, Runs pub mac Cells.code bank mem es z mz := by
    constructor
    · intro hi
      exact ((Code.execute_iff_runs (by decide : Cells.code.withoutAccept=true)).mp
        ((accept (es.map TeamRAM.Event.choices) es).mpr ⟨hi,rfl⟩)).1
    · rintro ⟨_,_,r⟩; exact ((accept _ es).mp r.execute).1
  have later {es z mz} (r : Runs pub mac Cells.code bank mem es z mz) :
      ∃ gs t mt, Runs pub mac CubePacket.code z mz gs t mt ∧ Within Y.cost (TeamScales.width n (1/2)) (n^25) gs ∧
        weight pub lib (Cells.terminals F codec) fuel CubePacket.code z gs = ∏ i, Y.scalar i ∧
        ∀ fs v mv, Runs pub mac CubePacket.code z mz fs v mv → fs=gs := by
    obtain rfl := Cells.post_memory_for X codec cells r
    obtain ⟨gs,t,mt,path,limit,v,_,only⟩ := CubePacket.run Y pub (CompactMachine.siteLibrary codec.driver)
      (fun _ => signedReturn) fuel z (X.post mem) cube wide clock
    exact ⟨gs,t,mt,path,⟨limit.cost,fun e he => (limit.length e he).trans oneWord,
      fun e he => (limit.choices e he).trans (Nat.zero_le _)⟩,v,fun fs u mu rr => (only fs u mu rr).1⟩
  obtain ⟨paths,steps,limits,weighted⟩ := continue_histories pub lib (Cells.terminals F codec) fuel Cells.code CubePacket.code bank mem initial
    (X.validatorCost pub mem+X.scalarCost) Y.cost (TeamScales.width n (1/2)) (n^25) (∏ i, Y.scalar i)
    admit cost (fun a b => Cells.same_post a b) later
  refine ⟨paths,?_,limits,?_⟩
  · intro bs es
    exact (Code.execute_iff_runs (by decide : code.withoutAccept=true)).trans (and_congr_left fun _ => (steps es).symm)
  · exact weighted.trans (congrArg (· * ∏ i, Y.scalar i) val)

/-- Dense cell packets followed by the cube vertex lookups give the local product
of the validator weights, field reports, and cube entries. -/
theorem prepared_value (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (n : ℕ)
    (cells : Cells.Prepared X pub mem n) (cube : CubePacket.Prepared Y pub (X.post mem))
    (wide : 2*Fintype.card F<w) (clock : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2)) :
    let fuel := CompactMachine.nativeClock n
    let lib := Cells.library F
    let mac := TeamSiteEvents.macros lib fuel
    let f := CellDispatch.Frame.ofMemory pub mem
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ bs es, execute (code.program.fetch pub mac) ⟨0,bank⟩ mem bs = some es ↔ es∈paths ∧ es.map TeamRAM.Event.choices=bs) ∧
      (∀ es ∈ paths, Within (X.validatorCost pub mem+X.scalarCost+Y.cost) (TeamScales.width n (1/2)) (n^25) es) ∧
      (∑ es ∈ paths, weight pub lib (Cells.terminals F) fuel code bank es) =
        ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i :=
  prepared_value_for X Y .dense pub bank mem n cells cube wide clock oneWord

end FiniteEvaluator.CellsCube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCellsCubeNative
section
/-! # Charged field path sum of the sparse-cell and cube evaluator

The cube continuation consumes the true post-cell RAM image. The full wide
startup and positive dispatch retain their native cost and read both private
routines at the program counters of the assembled table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CellsCube

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins TeamContraction FiniteDiagonal
open scoped BigOperators Classical

variable {w dim b h K d : ℕ} {F : Type*} [Field F] [Fintype F]
variable (X : Cells.Inputs F) (Y : CubePacket.Inputs dim b h K d F) (pub : Arg → Word w)

/-- All real charged returns of the consecutive validator, report and cube stages
have total field value equal to the three corresponding products. -/
theorem bounded_prepared_for (codec : Cells.Codec) (bank : Bank w) (mem : Memory w) (n ticks burst clock : ℕ)
    (cells : Cells.Prepared X pub mem n codec) (cube : CubePacket.Prepared Y pub (X.post mem))
    (wide : 2*Fintype.card F<w) (fuel : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2))
    (time : X.validatorCost pub mem+X.scalarCost+Y.cost ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let f := CellDispatch.Frame.ofMemory pub mem
    boundedWeight pub (Cells.library F codec) (Cells.terminals F codec) (CompactMachine.nativeClock n) code bank mem ticks burst clock =
      ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i := by
  obtain ⟨paths,accept,limits,val⟩ := prepared_value_for X Y codec pub bank mem n cells cube wide fuel oneWord
  apply Eq.trans (boundedWeight_eq_history_sum pub _ _ _ paths (by decide) accept _) val
  intro es he
  have q := limits es he
  exact ⟨q.cost.trans time,fun e hh => (q.length e hh).trans words,fun e hh => (q.choices e hh).trans choices⟩

/-- All real charged returns of the consecutive validator, report and cube stages
have total field value equal to the three corresponding products. -/
theorem bounded_prepared (bank : Bank w) (mem : Memory w) (n ticks burst clock : ℕ)
    (cells : Cells.Prepared X pub mem n) (cube : CubePacket.Prepared Y pub (X.post mem))
    (wide : 2*Fintype.card F<w) (fuel : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2))
    (time : X.validatorCost pub mem+X.scalarCost+Y.cost ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let f := CellDispatch.Frame.ofMemory pub mem
    boundedWeight pub (Cells.library F) (Cells.terminals F) (CompactMachine.nativeClock n) code bank mem ticks burst clock =
      ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i :=
  bounded_prepared_for X Y pub .dense bank mem n ticks burst clock cells cube wide fuel oneWord time words choices

/-- Execute wide startup and the positive tag before the combined local evaluator.
The total tick limit charges the actual startup, broadcast, selector, sparse
validation, scalar readback and cube lookup. -/
theorem wide_prepared (n : ℕ) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (bank : Bank w) {pre post after hs loaded mb}
    (startup : Runs pub (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock n)) wideStartup bank
      (Evaluator.processorMemory fields w) pre post after)
    (header : Runs pub (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock n)) readBroadcast post after hs loaded mb)
    (stable : f.Stable (readings loaded)) (positive : (mb f.dst).val ≠ 0)
    (ticks burst clock : ℕ) (cells : Cells.Prepared X pub mb n) (cube : CubePacket.Prepared Y pub (X.post mb))
    (wide : 2*Fintype.card F<w) (fuel : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2))
    (time : pre.length+hs.length+2 + (X.validatorCost pub mb+X.scalarCost+Y.cost) ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let M := Evaluator.processorMachine (dispatchTable wideStartup code) pub
      (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock n)) bank fields
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    let localFrame := CellDispatch.Frame.ofMemory pub mb
    (∑ p : NativePath M ticks burst clock,
      weight pub (Cells.library F) (Cells.terminals F) (CompactMachine.nativeClock n) (dispatchTable wideStartup code) bank p.val) =
      ((((localFrame.ownedRows mb 0 localFrame.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i :=
  (positive_native_sum pub _ _ _ code fields f bank startup header stable positive (by decide) _ _ _ (by omega)).trans
    (bounded_prepared X Y pub _ mb n _ _ _ cells cube wide fuel oneWord (by omega) words choices)

end FiniteEvaluator.CellsCube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorBoundedSequence
section
/-! # Chronological field sums across a charged evaluator sequence

A returning prefix can spend different amounts of time on different private
choices. Each continuation uses the exact remaining tick budget and the bank
and shared memory returned by that particular prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamContraction
open scoped BigOperators Classical

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]

private theorem within_seq {es fs : List (TeamRAM.Event w)} {ticks burst clock : ℕ} :
    Within ticks burst clock (es++fs) ↔ Within ticks burst clock es ∧
      Within (ticks-traceCost es) burst clock fs := by
  have eq : traceCost (es++fs) = traceCost es+traceCost fs := VPVNP.RAMBuckets.cost_append ..
  constructor
  · intro h
    have ct : traceCost (es++fs) ≤ ticks := h.cost
    rw [eq] at ct
    exact ⟨⟨(Nat.le_add_right ..).trans ct,fun e he => h.length e (List.mem_append_left _ he),
      fun e he => h.choices e (List.mem_append_left _ he)⟩,
      ⟨by change traceCost fs ≤ _; omega,fun e he => h.length e (List.mem_append_right _ he),
        fun e he => h.choices e (List.mem_append_right _ he)⟩⟩
  · rintro ⟨a,b⟩
    have ac : traceCost es ≤ ticks := a.cost
    have bc : traceCost fs ≤ ticks-traceCost es := b.cost
    exact ⟨eq.trans_le (by omega),fun e he => (List.mem_append.mp he).elim (a.length e) (b.length e),
      fun e he => (List.mem_append.mp he).elim (a.choices e) (b.choices e)⟩

variable (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
variable (a b : Code) (s : Bank w) (mem : Memory w) (ticks burst clock : ℕ)

/-- Split a genuine bounded execution exactly at its native sequence boundary.
Both stages retain their true event choices and the same word and private caps. -/
noncomputable def chargedSeqEquiv (mac : TeamOpcode.Macros w 8) :
    (Σ x : Evaluator.BoundedReturns a pub mac s mem ticks burst clock,
      Evaluator.BoundedReturns b pub mac x.val.val.2.1 x.val.val.2.2 (ticks-traceCost x.val.val.1) burst clock) ≃
      Evaluator.BoundedReturns (.seq a b) pub mac s mem ticks burst clock := by
  let Raw := Σ x : Evaluator.Returns a pub mac s mem, Evaluator.Returns b pub mac x.val.2.1 x.val.2.2
  let both (z : Raw) := Within ticks burst clock z.1.val.1 ∧ Within (ticks-traceCost z.1.val.1) burst clock z.2.val.1
  let combine := Evaluator.seqReturnEquiv a b pub mac s mem
  let check := combine.subtypeEquiv (p := both) (q := fun z => Within ticks burst clock z.val.1) fun z =>
    (within_seq (es := z.1.val.1) (fs := z.2.val.1)).symm
  refine Equiv.trans ?_ check
  exact ⟨fun ⟨x,y⟩ => ⟨⟨x.val,y.val⟩,x.property,y.property⟩,
    fun z => ⟨⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩⟩,fun _ => rfl,fun _ => rfl⟩

/-- Native events of the full charged sequence are exactly those of the prefix
followed by the events from its true post-state. -/
theorem chargedSeqEquiv_events (mac : TeamOpcode.Macros w 8)
    (x : Evaluator.BoundedReturns a pub mac s mem ticks burst clock)
    (y : Evaluator.BoundedReturns b pub mac x.val.val.2.1 x.val.val.2.2 (ticks-traceCost x.val.val.1) burst clock) :
    (chargedSeqEquiv pub a b s mem ticks burst clock mac ⟨x,y⟩).val.val.1 = x.val.val.1++y.val.val.1 := rfl

/-- The exact bounded field sum for consecutive linked stages, including
arbitrary guessed prefixes and any resource cutoff that truncates a continuation. -/
theorem boundedWeight_seq (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ) :
    let mac := TeamSiteEvents.macros (w := w) lib fuel
    letI := Fintype.ofFinite (Evaluator.BoundedReturns a pub mac s mem ticks burst clock)
    boundedWeight pub lib ret fuel (.seq a b) s mem ticks burst clock =
      ∑ x : Evaluator.BoundedReturns a pub mac s mem ticks burst clock,
        weight pub lib ret fuel a s x.val.val.1 *
          boundedWeight pub lib ret fuel b x.val.val.2.1 x.val.val.2.2 (ticks-traceCost x.val.val.1) burst clock := by
  intro mac
  let A := Evaluator.BoundedReturns a pub mac s mem ticks burst clock
  let B (x : A) := Evaluator.BoundedReturns b pub mac x.val.val.2.1 x.val.val.2.2 (ticks-traceCost x.val.val.1) burst clock
  let := Fintype.ofFinite A
  let (x : A) := Fintype.ofFinite (B x)
  let := Fintype.ofFinite (Evaluator.BoundedReturns (.seq a b) pub mac s mem ticks burst clock)
  let E := chargedSeqEquiv pub a b s mem ticks burst clock mac
  unfold boundedWeight
  rw [← E.sum_comp (fun z => weight pub lib ret fuel (.seq a b) s z.val.val.1),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact weight_seq pub lib ret fuel x.val.property y.val.property

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorBoundedReassociation
section
/-! # Moving a sequence boundary in a compiled field evaluator

Rebracketing a list of stages preserves each real event history, both returned
states, the three charged limits and every field scalar. Each side fetches
private calls from its own emitted program counter table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamContraction
open scoped BigOperators Classical

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]
variable (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)

private theorem reassociate_run (mac : TeamOpcode.Macros w 8) (stages : List Code) (a b : Code) {s mem es t mt} :
    Runs pub mac (stages.foldr Code.seq (.seq a b)) s mem es t mt ↔
      Runs pub mac (.seq (stages.foldr Code.seq a) b) s mem es t mt := by
  induction stages generalizing s mem es t mt with
  | nil => rfl
  | cons c cs ih =>
    constructor
    · intro r
      obtain ⟨u,mu,fs,gs,rfl,first,rest⟩ := Runs.seq_iff.mp r
      obtain ⟨v,mv,hs,ys,rfl,mid,last⟩ := Runs.seq_iff.mp (ih.mp rest)
      exact List.append_assoc .. ▸ (first.seq mid).seq last
    · intro r
      obtain ⟨v,mv,xs,ys,rfl,left,last⟩ := Runs.seq_iff.mp r
      obtain ⟨u,mu,fs,hs,rfl,first,mid⟩ := Runs.seq_iff.mp left
      exact (List.append_assoc ..).symm ▸ first.seq (ih.mpr (mid.seq last))

/-- On each physical returning run, moving the final sequence boundary retains
the fetched field product, including the individual private routine identifiers. -/
theorem reassociate_weight (stages : List Code) (a b : Code) {s mem es t mt}
    (run : Runs pub (TeamSiteEvents.macros lib fuel) (stages.foldr Code.seq (.seq a b)) s mem es t mt) :
    weight pub lib ret fuel (stages.foldr Code.seq (.seq a b)) s es =
      weight pub lib ret fuel (.seq (stages.foldr Code.seq a) b) s es := by
  induction stages generalizing s mem es t mt with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨u,mu,fs,gs,rfl,first,rest⟩ := Runs.seq_iff.mp run
    obtain ⟨v,mv,hs,ys,rfl,mid,last⟩ := Runs.seq_iff.mp ((reassociate_run pub (TeamSiteEvents.macros lib fuel) cs a b).mp rest)
    simp only [List.foldr_cons]
    rw [weight_seq pub lib ret fuel first rest,ih rest,weight_seq pub lib ret fuel mid last,
      ← List.append_assoc,weight_seq pub lib ret fuel (first.seq mid) last,weight_seq pub lib ret fuel first mid,mul_assoc]

/-- Changing a bracket in the physical stage sequence preserves each returning
history and its complete final state, also with the exact three cutoffs. -/
noncomputable def reassociateEquiv (mac : TeamOpcode.Macros w 8) (stages : List Code) (a b : Code) (s : Bank w) (mem : Memory w)
    (ticks burst clock : ℕ) :
    Evaluator.BoundedReturns (stages.foldr Code.seq (.seq a b)) pub mac s mem ticks burst clock ≃
      Evaluator.BoundedReturns (.seq (stages.foldr Code.seq a) b) pub mac s mem ticks burst clock := by
  let E : Evaluator.Returns (stages.foldr Code.seq (.seq a b)) pub mac s mem ≃
      Evaluator.Returns (.seq (stages.foldr Code.seq a) b) pub mac s mem :=
    Equiv.subtypeEquivRight fun _ => reassociate_run pub mac stages a b
  exact E.subtypeEquiv fun _ => Iff.rfl

/-- Every charged history retains all original events, registers and shared
memory under the sequence reassociation. -/
theorem reassociateEquiv_val (mac : TeamOpcode.Macros w 8) (stages : List Code) (a b : Code) (s : Bank w) (mem : Memory w)
    (ticks burst clock : ℕ) (x : Evaluator.BoundedReturns (stages.foldr Code.seq (.seq a b)) pub mac s mem ticks burst clock) :
    (reassociateEquiv pub mac stages a b s mem ticks burst clock x).val.val = x.val.val := rfl

/-- Exact bounded sum equality for a finite list of linked source fragments, with
identical post-state and trace costs on both sides of the regrouping. -/
theorem reassociate_boundedWeight (stages : List Code) (a b : Code) (s : Bank w) (mem : Memory w)
    (ticks burst clock : ℕ) :
    boundedWeight pub lib ret fuel (stages.foldr Code.seq (.seq a b)) s mem ticks burst clock =
      boundedWeight pub lib ret fuel (.seq (stages.foldr Code.seq a) b) s mem ticks burst clock := by

  let left := stages.foldr Code.seq (.seq a b)
  let right := Code.seq (stages.foldr Code.seq a) b
  let mac := TeamSiteEvents.macros (w := w) lib fuel
  let charged := reassociateEquiv pub mac stages a b s mem ticks burst clock
  let := Fintype.ofFinite (Evaluator.BoundedReturns left pub mac s mem ticks burst clock)
  let := Fintype.ofFinite (Evaluator.BoundedReturns right pub mac s mem ticks burst clock)
  unfold boundedWeight
  apply Finset.sum_equiv charged (by simp)
  exact fun x _ => reassociate_weight pub lib ret fuel stages a b x.val.property

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCodecWitness
section
/-! # Report-dependent field descriptions for a single fixed physical decoder

The private report choices change the bytes described at the source. Every
sparse description nevertheless drives the same physical table and field
return. This permits one fixed machine before any report choices are made.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA

/-- Use the attained logical sparse fields in the proof of a fixed decoder. -/
def Cells.Codec.withFields (codec : Cells.Codec) (fields : ℕ → SparseExterior.Field) : Cells.Codec :=
  match codec with
  | .dense => .dense
  | .sparse _ => .sparse fields

/-- For every trace budget the proof's fields yield exactly the same native
field weighted sum on the actual instruction table. -/
theorem Cells.Codec.bounded_withFields {F : Type*} [Field F] [Fintype F] {w : ℕ}
    (codec : Cells.Codec) (fields : ℕ → SparseExterior.Field) (pub : Arg → Word w)
    (fuel : ℕ) (c : Code) (s : Bank w) (m : Memory w) (ticks burst clock : ℕ) :
    boundedWeight pub (Cells.library F (codec.withFields fields)) (Cells.terminals F (codec.withFields fields))
      fuel c s m ticks burst clock =
    boundedWeight pub (Cells.library F codec) (Cells.terminals F codec) fuel c s m ticks burst clock := by
  cases codec <;> rfl

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end
