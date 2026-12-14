-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0315x2
import OAI.Fused.B0324
import OAI.Fused.B0255x3
import OAI.Fused.B0290
import OAI.Fused.B0278x1
import OAI.Fused.B0312
import OAI.Fused.B0301x2
import OAI.Fused.B0287x1
import OAI.Fused.B0326
import OAI.Fused.B0135
import OAI.Fused.B0315x3
import OAI.Fused.B0315x0

-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryPhysical
section
/-! # Reading sorted packet sections from the physical geometry return

A fixed Boolean frame combines public-word sorting and its validity wire, and the
shared RAM evaluates it from the actual literal stripes. Section base and word count
are obtained from two positions in the return's own memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding GeometryAdvice RoutingISA.CellPacket

variable {σ : Type*} [Fintype σ] {b k w u : ℕ}

/-- Join the runtime key/payload pin rows and upstream validity flag with one sort.
The dense output is the sorted payload bank followed by the inverse-address bank. -/
noncomputable def geometry (source : Frame σ (Stable.Input b k w ⊕ Unit)) :
    Frame σ (Outputs (2^b+2^b) w) :=
  let sorted := (sortedFrame b k w).subst (Frame.initial (Sum.inl : Stable.Input b k w → _ ⊕ Unit))
  (sorted.withInput.select (fun i : Outputs (2^b+2^b) w => i.elim
    (fun p => .inr (finSumFinEquiv.symm p.1,p.2)) (fun _ => .inl (.inr ())))).subst source

/-- No extra logic is needed to retain the validity flag or to number the two banks. -/
theorem geometry_size (source : Frame σ (Stable.Input b k w ⊕ Unit)) :
    (geometry source).size = source.size + (sortedFrame b k w).size := by
  simp [geometry,Frame.subst_size]

/-- The geometry stage preserves the source's own profile validity check. -/
theorem geometry_valid (source : Frame σ (Stable.Input b k w ⊕ Unit)) (x : σ → Bool) :
    (geometry source).eval x (.inr ()) = source.eval x (.inr ()) := by simp [geometry]

private theorem geometry_word (source : Frame σ (Stable.Input b k w ⊕ Unit)) (x : σ → Bool)
    (p : Bank b) (j : Fin w) :
    (geometry source).eval x (.inl (finSumFinEquiv p,j)) =
      (sortedFrame b k w).eval (fun i => source.eval x (.inl i)) (p,j) := by
  simp only [geometry, Frame.subst_eval, Frame.select_eval, Sum.elim_inl, Equiv.symm_apply_apply, Frame.withInput_eval_inr]
  congr 1
  funext i
  exact Frame.initial_eval _ _ _

/-- The two scalar loads required to address one section of the geometry output. -/
def sectionRange (mem : ℕ → ℕ) (dest : ℕ) (lo hi : Fin (2^b)) : ℕ × ℕ :=
  let l := mem (dest + (2^b+lo.val))
  let r := mem (dest + (2^b+hi.val))
  (dest+l+1,r-l-1)

/-- Reading a selected cell section from any two physical sort-result banks. -/
theorem range_read (key payload : Fin (2^b) → ℕ) (mem : ℕ → ℕ) (dest : ℕ)
    (π : Equiv.Perm (Fin (2^b))) (rank : Monotone fun i => 2*key (π i)*2^b+(π i).val)
    (words : ∀ i, mem (dest+i.val) = payload (π i))
    (locations : ∀ i, mem (dest+(2^b+i.val)) = (π.symm i).val)
    (lo hi : Fin (2^b)) (same : key lo = key hi) :
    (sectionRange mem dest lo hi).2 = (inside (key) lo hi).length ∧
    WordsAt mem (sectionRange mem dest lo hi).1 ((inside (key) lo hi).map (payload)) := by
  simp only [sectionRange,locations]
  refine ⟨interval_count _ π rank lo hi same,?_⟩
  rw [← inside_sorted _ π rank lo hi same,List.map_ofFn]
  intro j
  let i : Fin ((π.symm hi).val-(π.symm lo).val-1) := ⟨j.val,by simpa using j.isLt⟩
  have hw := words (innerIndex (π.symm lo) (π.symm hi) i)
  simpa [innerIndex,i,Nat.add_assoc] using hw

set_option maxRecDepth 4000 in
/-- Actual accepted RAM execution places every compact public packet interval at the
addresses read from its original marker rows. The assumptions are the striped literal
input, profile validity, and allocation bounds of the existing physical evaluator. -/
theorem execute_sections (source : Frame σ (Stable.Input b k w ⊕ Unit)) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w) (f : BroadcastFrame)
    (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout)
    (base start : ℕ) (src : Fin u → ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val) (positionsFit : 2^b ≤ 2^w) :
    let g := geometry source
    let t := compile g pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let raw := fun i => source.eval input (.inl i)
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    source.eval input (.inr ()) = true →
    ∃ es z mz, Runs pub mac reconstruct s m es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (2^b+2^b) w w ∧
      (∀ lo hi : Fin (2^b), Stable.key raw lo = Stable.key raw hi →
        (sectionRange (readings mz) l.dest lo hi).2 = (inside (Stable.key raw) lo hi).length ∧
        WordsAt (readings mz) (sectionRange (readings mz) l.dest lo hi).1
          ((inside (Stable.key raw) lo hi).map (Stable.weight raw))) ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro g t input raw layout physical valid
  have accept : g.eval input (.inr ()) = true := (geometry_valid ..).trans valid
  obtain ⟨es,z,mz,run,ticks,output,unique⟩ :=
    (frame_execute pub mac s m f a L P l base start src g pins x fit space layout physical).2 accept
  obtain ⟨π,rank,payload,position⟩ := sortedFrame_values raw positionsFit
  have read (p : Bank b) : readings mz (l.dest+(finSumFinEquiv p).val) =
      value (fun j => (sortedFrame b k w).eval raw (p,j)) := by
    rw [readings,output]
    simp only [g,geometry_word,word,Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (value_lt _)
  refine ⟨es,z,mz,run,ticks,fun lo hi same => range_read (Stable.key raw) (Stable.weight raw) (readings mz) l.dest π rank
    (fun i => (read (.inl i)).trans (payload i)) (fun i => (read (.inr i)).trans (position i)) lo hi same,unique⟩

end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryDirectory
section
/-! # Dynamic chunk descriptors from sorted public-word positions

The first sort computes the rank of every public word. The public chunk descriptor
can therefore use the actual RAM address of its first word and the distance to its
last word, even as sites move across cells. The descriptor sort uses the same
evaluated input frame and retains all the original validity and word outputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding Packing.Word

/-- Upstream public word rows, the cell keys of the descriptor rows, numerical
operand wires such as received site bases, and a profile validity wire. -/
abbrev Columns (p d k w : ℕ) (E : Type*) :=
  Stable.Input p k w ⊕ ((Fin (2^d) × Fin k) ⊕ ((E × Fin w) ⊕ Unit))

private abbrev Prepared (p d k w : ℕ) (E : Type*) := Columns p d k w E ⊕ (Bank p × Fin w)

variable {σ E : Type*} [Fintype σ] [Fintype E] {p d k w : ℕ}

/-- First public RAM payload address, measured from the start of the sorted array. -/
def addressExpr (dest : ℕ) (first : Fin (2^p)) : WidthExpr (E ⊕ Fin (2^p)) :=
  .binary .add (.const dest) (.field (.inr first))

/-- Inclusive number of public words in a nonempty part. -/
def extentExpr (first last : Fin (2^p)) : WidthExpr (E ⊕ Fin (2^p)) :=
  .binary .add (.binary .sub (.field (.inr last)) (.field (.inr first))) (.const 1)

/-- The three expression fields of a public word chunk in the second sort. -/
def publicDescriptor (dest : ℕ) (first last : Fin (2^p)) : Fin 3 → WidthExpr (E ⊕ Fin (2^p)) :=
  ![.const 0,addressExpr dest first,extentExpr first last]

/-- A private chunk descriptor exposes just the geometry's absolute slot address
and common length-header width. -/
def privateDescriptor (slot : E) (header : ℕ) : Fin 3 → WidthExpr (E ⊕ Fin (2^p)) :=
  ![.const 1,.field (.inl slot),.const header]

private def pin (r : (E ⊕ Fin (2^p)) × Fin w) : Prepared p d k w E :=
  r.1.elim (fun e => .inl (.inr (.inr (.inl (e,r.2))))) (fun i => .inr (.inr i,r.2))

private noncomputable def valuesFrame (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) :
    Frame (Prepared p d k w E) (Fin (2^d) × Fin w) :=
  let one := fun i => ((expr i).frame w).subst (Frame.initial (pin (d := d) (k := k)))
  ((Crossing.exists_parallelFrames (out := fun _ : Fin (2^d) => Fin w) one).choose).select
    fun ij => ⟨ij.1,ij.2⟩

private theorem valuesFrame_size (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) :
    (valuesFrame (k := k) (w := w) expr).size ≤ 1 + (∑ i, (expr i).nodes)*(100*(w+1)^2) := by
  let leaf := fun i => ((expr i).frame w).subst (Frame.initial (pin (d := d) (k := k)))
  have hs := (Crossing.exists_parallelFrames (out := fun _ : Fin (2^d) => Fin w) leaf).choose_spec.1
  have hl (i) : (leaf i).size ≤ (expr i).nodes*(100*(w+1)^2) := by
    simpa only [leaf,Frame.subst_size,Frame.initial_size,zero_add] using (expr i).frame_size w
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  rw [← Finset.sum_mul] at hsum
  exact hs.trans (Nat.add_le_add_left hsum 1)

private theorem valuesFrame_eval (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p)))
    (z : Prepared p d k w E → Bool) (i : Fin (2^d)) :
    let h := fun r => value fun j => z (pin (r,j))
    (expr i).Fits w h → value (fun j => (valuesFrame expr).eval z (i,j)) = (expr i).eval h := by
  intro h fit
  let leaf := fun i => ((expr i).frame w).subst (Frame.initial (pin (d := d) (k := k)))
  have get := (Crossing.exists_parallelFrames (out := fun _ : Fin (2^d) => Fin w) leaf).choose_spec.2
  have hw (j) : (valuesFrame expr).eval z (i,j) = ((expr i).frame w).eval (fun r => z (pin r)) j := by
    rw [valuesFrame,Frame.select_eval,get]
    simp only [leaf,Frame.subst_eval]
    congr 1
    funext r
    exact Frame.initial_eval _ _ _
  simp only [hw]
  exact (expr i).frame_value w (fun r => z (pin r)) fit

private noncomputable def pre (source : Frame σ (Columns p d k w E)) : Frame σ (Prepared p d k w E) :=
  (((sortedFrame p k w).subst (Frame.initial Sum.inl)).withInput).subst source

private noncomputable def descRows (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) :
    Frame (Prepared p d k w E) (Stable.Input d k w) :=
  (valuesFrame expr).withInput.select fun r => r.2.elim
    (fun j => .inl (.inl (.inr (.inl (r.1,j))))) (fun j => .inr (r.1,j))

/-- Global output order consists of the two public word banks, then the two chunk
descriptor banks. Each pair holds sorted payload and inverse position. -/
abbrev Total (p d : ℕ) := (2^p+2^p)+(2^d+2^d)

/-- Fixed joint frame. The public word sort is evaluated once, before any chunk
address is formed. Its payload and both banks of marker positions survive. -/
noncomputable def joint (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) : Frame σ (Outputs (Total p d) w) :=
  let second := (sortedFrame d k w).subst (descRows expr)
  let read (i : Outputs (Total p d) w) : Prepared p d k w E ⊕ (Bank d × Fin w) :=
    i.elim (fun r => (finSumFinEquiv.symm r.1).elim
      (fun j => .inl (.inr (finSumFinEquiv.symm j,r.2))) (fun j => .inr (finSumFinEquiv.symm j,r.2)))
      (fun _ => .inl (.inl (.inr (.inr (.inr ())))))
  (second.withInput.select read).subst (pre source)

/-- Two Batcher frames and one arithmetic expression of constant size per
descriptor word suffice. All incoming geometry gates are charged exactly once. -/
theorem joint_size (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) :
    (joint source expr).size ≤ source.size + (sortedFrame p k w).size + (sortedFrame d k w).size +
      1 + (∑ i, (expr i).nodes)*(100*(w+1)^2) := by
  have hs := valuesFrame_size (k := k) (w := w) expr
  simp only [joint,Frame.subst_size,Frame.select_size,Frame.withInput_size,pre,
    Frame.initial_size,zero_add,descRows]
  omega

/-- Public operand values and actual returned rank words of the first sort. -/
def operands (up : Columns p d k w E → Bool) (π : Equiv.Perm (Fin (2^p))) :
    E ⊕ Fin (2^p) → ℕ :=
  Sum.elim (fun e => value fun j => up (.inr (.inr (.inl (e,j))))) (fun i => (π.symm i).val)

/-- Each bank is located at its static offset in the dense native output array. -/
def outputIndex (r : Bank p ⊕ Bank d) : Fin (Total p d) :=
  finSumFinEquiv (r.map finSumFinEquiv finSumFinEquiv)

private theorem pre_value (source : Frame σ (Columns p d k w E)) (x : σ → Bool) (pnt : Bank p × Fin w) :
    (pre source).eval x (.inr pnt) = (sortedFrame p k w).eval (fun i => source.eval x (.inl i)) pnt := by
  simp only [pre,Frame.subst_eval,Frame.withInput_eval_inr]
  congr 1
  funext i
  exact Frame.initial_eval _ _ _

private theorem pre_input (source : Frame σ (Columns p d k w E)) (x : σ → Bool) (pnt : Columns p d k w E) :
    (pre source).eval x (.inl pnt) = source.eval x pnt := by simp [pre]

/-- The retained validation wire belongs to the upstream geometry frame. -/
theorem joint_valid (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) (x : σ → Bool) :
    (joint source expr).eval x (.inr ()) = source.eval x (.inr (.inr (.inr ()))) := by
  simp [joint,pre_input]

private theorem joint_first (source : Frame σ (Columns p d k w E)) (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p)))
    (x : σ → Bool) (r : Bank p) (j : Fin w) :
    (joint source expr).eval x (.inl (outputIndex (.inl r),j)) =
      (sortedFrame p k w).eval (fun i => source.eval x (.inl i)) (r,j) := by
  simp [joint,outputIndex,pre_value]

private theorem joint_second (source : Frame σ (Columns p d k w E)) (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p)))
    (x : σ → Bool) (r : Bank d) (j : Fin w) :
    (joint source expr).eval x (.inl (outputIndex (.inr r),j)) =
      (sortedFrame d k w).eval ((descRows expr).eval ((pre source).eval x)) (r,j) := by
  simp [joint,outputIndex]

/-- Both actual sorting permutations, payload banks and returned-position banks of
the single shared circuit. The descriptor values use the real first-sort positions. -/
theorem joint_values (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) (x : σ → Bool)
    (hp : 2^p ≤ 2^w) (hd : 2^d ≤ 2^w) :
    let up := source.eval x
    let raw := fun i => up (.inl i)
    let key := fun (i : Fin (2^d)) => value fun j => up (.inr (.inl (i,j)))
    let read := fun r => value fun j => (joint source expr).eval x (.inl (outputIndex r,j))
    ∃ π : Equiv.Perm (Fin (2^p)), Monotone (fun u => 2*Stable.key raw (π u)*2^p+(π u).val) ∧
      (∀ u, read (.inl (.inl u)) = Stable.weight raw (π u)) ∧
      (∀ u, read (.inl (.inr u)) = (π.symm u).val) ∧
      ((∀ i, (expr i).Fits w (operands up π)) → ∃ τ : Equiv.Perm (Fin (2^d)),
        Monotone (fun u => 2*key (τ u)*2^d+(τ u).val) ∧
        (∀ u, read (.inr (.inl u)) = (expr (τ u)).eval (operands up π)) ∧
        ∀ u, read (.inr (.inr u)) = (τ.symm u).val) := by
  intro up raw key read
  obtain ⟨π,rank,words,ranks⟩ := sortedFrame_values raw hp
  have first (r : Bank p) : read (.inl r) = value (fun j => (sortedFrame p k w).eval raw (r,j)) :=
    congrArg value (funext fun j => joint_first source expr x r j)
  refine ⟨π,rank,fun u => (first _).trans (words u),fun u => (first _).trans (ranks u),?_⟩
  intro fit
  let z := (pre source).eval x
  let input := (descRows expr).eval z
  have heq : (fun r => value fun j => z (pin (r,j))) = operands up π := by
    funext r
    cases r with
    | inl e => simp [pin,z,operands,pre_input,up]
    | inr i =>
      simp only [pin,Sum.elim_inr,z,pre_value,operands]
      exact ranks i
  have keys (i) : Stable.key input i = key i := by
    simp [Stable.key,input,descRows,z,pre_input,key,up]
  have nums (i) : Stable.weight input i = (expr i).eval (operands up π) := by
    have fit' := heq.symm ▸ fit i
    simpa [Stable.weight,input,descRows,heq] using valuesFrame_eval expr z i fit'
  obtain ⟨τ,order,word,rank'⟩ := sortedFrame_values input hd
  have second (r : Bank d) : read (.inr r) = value (fun j => (sortedFrame d k w).eval input (r,j)) :=
    congrArg value (funext fun j => joint_second source expr x r j)
  exact ⟨τ,by simpa only [keys] using order,fun u => (second _).trans ((word u).trans (nums _)),
    fun u => (second _).trans (rank' u)⟩

end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskPackets
section
/-! # Typed packet rows from sorted descriptor markers and external bit banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM CellPacketGeometry
open scoped Classical

variable {Site : Type} (l : Layout) (mem : ℕ → ℕ) (p : ℕ → CellPacket.Placed Site)

/-- The current placed cell with the actual runtime addresses used by the task builder.
The public compact rows and original private box sources retain the geometry sort's order. -/
def Layout.atCell (c : ℕ) : CellPacket.Placed Site :=
  { p c with
    descriptorBase := l.sorted+mem (l.sorted+l.padded+c)+1
    externalBase := mem (l.banks+2*c+1)
    scratchBase := l.scratch+l.scratchStride*c
    burstBase := l.bursts+l.burstStride*c }

/-- The seven-word initializer task of one compact local row. -/
noncomputable def Layout.task (j : ℕ) : TypedBatch.Task :=
  let c := globalCell l mem j
  ⟨(l.atCell mem p c).task,l.call c⟩

/-- The returned sorted interval contains exactly the three words per placed chunk.
The supplied bit extent is the canonical wire extent plus the actual use/count tail. -/
structure Layout.Contents : Prop where
  /-- Stable marker order also holds for a cell with an empty section. -/
  order : ∀ c < l.cells, mem (l.sorted+l.padded+c) < mem (l.sorted+l.padded+(l.stops+c))
  /-- The exact true descriptor section length. -/
  chunks : ∀ c < l.cells, mem (l.sorted+l.padded+(l.stops+c))-mem (l.sorted+l.padded+c)-1 =
    3*(p c).task.chunks.length
  /-- The actual contiguous supplied bank, with its optional real tail and no reserved gap bits. -/
  external : ∀ c < l.cells, mem (l.offsets+2*l.cables+c)+mem (l.tails+c)=(p c).external.length

/-- The real inverse-sort section range supplies the chunk count used by the task builder. -/
theorem Layout.Contents.from_sections {b : ℕ} (pad : l.padded=2^b)
    (lo hi : Fin l.cells → Fin (2^b)) (ls : ∀ c, (lo c).val=c.val) (hs : ∀ c, (hi c).val=l.stops+c.val)
    (rank : ∀ c, mem (l.sorted+(2^b+(lo c).val)) < mem (l.sorted+(2^b+(hi c).val)))
    (span : ∀ c, (sectionRange mem l.sorted (lo c) (hi c)).2=3*(p c.val).task.chunks.length)
    (external : ∀ c < l.cells, mem (l.offsets+2*l.cables+c)+mem (l.tails+c)=(p c).external.length) :
    l.Contents mem p := by
  refine ⟨fun c hc => ?_,fun c hc => ?_,external⟩
  · simpa [ls,hs,pad,Nat.add_assoc] using rank ⟨c,hc⟩
  · simpa [sectionRange,ls,hs,pad,Nat.add_assoc] using span ⟨c,hc⟩

/-- Seven natural operand words of a typed task row in its native ABI order. -/
def parameters (t : TypedBatch.Task) : List ℕ :=
  [t.cell.descriptorBase,t.cell.descriptorBase+3*t.cell.chunks.length,t.cell.externalBase,t.cell.external.length,
    t.cell.scratchBase,t.cell.burstBase,t.callRow]

private theorem row_parameters (ok : l.Contents mem p) {c : ℕ} (hc : c < l.cells) :
    l.row mem c = parameters ⟨(l.atCell mem p c).task,l.call c⟩ := by
  have span := ok.chunks c hc
  have ord := ok.order c hc
  have ext := ok.external c hc
  have stop : l.sorted+mem (l.sorted+l.padded+(l.stops+c)) =
      l.sorted+mem (l.sorted+l.padded+c)+1+3*(p c).task.chunks.length := by omega
  simp only [Layout.row,parameters,Layout.atCell,CellPacket.Placed.task,stop,ext]
  rfl

/-- Every scalar frame input preceding the published task count survives the producer. -/
theorem Layout.published_field {w : ℕ} (room : l.Room mem w) {k : ℕ} (hn : k ≠ 90)
    (hc : k < 112) : l.published mem (l.frame+k)=mem (l.frame+k) := by
  rw [Layout.published,Function.update_of_ne (by omega : l.frame+k ≠ l.frame+90)]
  apply l.image_outside mem _ le_rfl
  have := room.outputs
  rintro (ha|⟨c,_,ha⟩|ha)
  · omega
  · unfold Layout.call at ha; omega
  · omega

/-- The owner in each global call row is the actual loaded placement owner. -/
theorem Layout.published_owner {w : ℕ} (room : l.Room mem w) {c : ℕ} (hc : c < l.cells) :
    l.published mem (l.call c)=l.owner mem c := by
  have := room.outputs.1
  rw [Layout.published,Function.update_of_ne (by unfold Layout.call; omega : l.call c ≠ l.frame+90)]
  exact l.image_owner mem room hc le_rfl

/-- Any actual typed initializer with these seven scalar fields receives the emitted row. -/
theorem stored_parameters {w : ℕ} (room : l.Room mem w) (after : Memory w)
    (hafter : readings after=l.published mem) {j : ℕ} (hj : j < l.before mem l.cells)
    (t : TypedBatch.Task) (hs : l.row mem (globalCell l mem j)=parameters t) :
    t.Stored after l.tasks j := by
  let c := globalCell l mem j
  obtain ⟨hc,ho,hj'⟩ := global_spec l mem hj
  have fields (b : Fin 7) :
      readings after (l.tasks+7*j+b.val) = (parameters t)[b.val]'(by exact b.isLt) := by
    have hword := l.image_word mem room hc le_rfl ho b
    have ha : l.tasks+7*j+b.val ≠ l.frame+90 := by have := room.outputs.2; omega
    rw [hafter,Layout.published,Function.update_of_ne ha,← hj']
    rw [hword]
    exact List.getElem_of_eq hs (by exact b.isLt)
  have a := fields 0
  have b := fields 1
  have c := fields 2
  have d := fields 3
  have e := fields 4
  have f := fields 5
  have g := fields 6
  simp (config := {decide:=true}) only [Fin.val_zero,Nat.add_zero,parameters,readings,List.getElem_cons_zero] at a
  exact ⟨a,b,c,d,e,f,g⟩

/-- Every word of a genuine placed typed row was stored by the native producer. -/
theorem stored {w : ℕ} (room : l.Room mem w) (ok : l.Contents mem p) (after : Memory w)
    (hafter : readings after=l.published mem) {j : ℕ} (hj : j < l.before mem l.cells) :
    (l.task mem p j).Stored after l.tasks j :=
  stored_parameters l mem room after hafter hj _ (row_parameters l mem p ok (global_spec l mem hj).1)

/-- The three global dispatch fields are preserved after building the compact local tasks. -/
theorem dispatch_frame {w : ℕ} (pub : Arg → Word w) (after : Memory w)
    (hp : (pub 0).val=l.frame) (fields : l.Fields mem) (room : l.Room mem w)
    (hafter : readings after=l.published mem) :
    CellDispatch.Frame.ofMemory pub after = ⟨l.team,l.calls,l.cells⟩ := by
  have keep (k : ℕ) (hk : k < 90) : readings after (l.frame+k)=mem (l.frame+k) := by
    rw [hafter,l.published_field mem room (by omega) (by omega)]
  unfold CellDispatch.Frame.ofMemory
  rw [hp]
  congr 1
  · simpa only [readings,Nat.add_zero] using (keep 0 (by decide)).trans fields.outer.1
  · exact (keep 14 (by decide)).trans fields.outer.2.2.1
  · exact (keep 15 (by decide)).trans fields.outer.2.2.2.1

/-- The owner-indexed dispatch condition is discharged for all globally owned cells by
the true row-to-cell bijection. Only the numeric burst cap remains as a parameter. -/
theorem placedRows {w n : ℕ} (pub : Arg → Word w) (after : Memory w)
    (hp : (pub 0).val=l.frame) (fields : l.Fields mem) (room : l.Room mem w)
    (hafter : readings after=l.published mem)
    (cap : ∀ j < l.before mem l.cells, ((l.task mem p j).cell.burst w).length ≤ TeamScales.width n (1/2)) :
    TypedBatch.PlacedRows pub after (l.task mem p) (l.before mem l.cells) n
      (fun c => TypedBatch.cellInput (l.atCell mem p c)) := by
  apply TypedBatch.PlacedRows.of_placed (l.atCell mem p) _ cap
  rw [dispatch_frame l mem pub after hp fields room hafter]
  intro c hc own
  have ha : (CellDispatch.Frame.mk l.team l.calls l.cells).address c=l.call c := by
    simp [CellDispatch.Frame.address,Layout.call,Nat.add_comm,Nat.mul_comm]
  change readings after ((CellDispatch.Frame.mk l.team l.calls l.cells).address c)=l.team at own
  rw [ha,hafter,l.published_owner mem room hc] at own
  refine ⟨l.before mem c,l.before_strict mem hc own,?_⟩
  simp only [Layout.task,global_at l mem hc own,ha,and_self]

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskAllocation
section
/-! # Allocated scratch, burst and source intervals of the owned task scan

Scratch and burst addresses use fixed strides indexed by the original global
cell. Only the live spans are written. The proofs also apply to a packet whose
reserved descriptor rows are updated by the supplemental sidecar prepass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM CellDispatch

variable (l : Layout) (mem : ℕ → ℕ)

/-- The order of the compact local table is strictly increasing in the global cell ID. -/
theorem global_strict {i j : ℕ} (ij : i < j) (hj : j < l.before mem l.cells) :
    globalCell l mem i < globalCell l mem j := by
  obtain ⟨_,oi,bi⟩ := global_spec l mem (ij.trans hj)
  obtain ⟨_,oj,bj⟩ := global_spec l mem hj
  by_contra! h
  rcases h.eq_or_lt with eqn|lt
  · rw [eqn] at bj; omega
  · have := l.before_strict mem lt oj; omega

/-- An actual read-only source lies before the scratch arena and outside the call table. -/
structure Layout.SourceRange (base len : ℕ) : Prop where
  /-- End of the supplied input. -/
  end_le : base+len ≤ l.scratch
  /-- This source cannot coincide with a call's published pointer or count. -/
  calls : base+len ≤ l.calls ∨ l.calls+3*l.cells ≤ base

/-- Scalar allocation bounds sufficient for all tasks in their actual ownership order. -/
structure Layout.Arenas (w : ℕ) (tasks : ℕ → TypedBatch.Task) : Prop where
  /-- The global owner table fits below the first scratch word. -/
  calls : l.calls+3*l.cells ≤ l.scratch
  /-- The compact task headers fit below the first scratch word. -/
  table : l.tasks+7*l.cells ≤ l.scratch
  /-- All allocated scratch windows end before the retained bursts. -/
  scratch : l.scratch+l.scratchStride*l.cells ≤ l.bursts
  /-- The seven scalar words retain the allocated starts, including after a supplemental update. -/
  starts : ∀ j < l.before mem l.cells,
    (tasks j).callRow=l.call (globalCell l mem j) ∧
    (tasks j).cell.scratchBase=l.scratch+l.scratchStride*globalCell l mem j ∧
    (tasks j).cell.burstBase=l.bursts+l.burstStride*globalCell l mem j
  /-- Every descriptor range used by a real task. -/
  descriptors : ∀ j < l.before mem l.cells, l.SourceRange (tasks j).cell.descriptorBase (3*(tasks j).cell.chunks.length)
  /-- Every actual external input span, including its compact report/use suffix. -/
  external : ∀ j < l.before mem l.cells, l.SourceRange (tasks j).cell.externalBase (tasks j).cell.external.length
  /-- Actual public and private chunk source ranges. -/
  chunks : ∀ j < l.before mem l.cells, ∀ chunk ∈ (tasks j).cell.chunks,
    chunk.endSource ≤ l.scratch ∧ (chunk.endSource ≤ l.calls ∨ l.calls+3*l.cells ≤ chunk.base)
  /-- A sparse task writes only its actual bit length and actual packed word length. -/
  widths : ∀ j < l.before mem l.cells,
    (tasks j).cell.payload.length ≤ l.scratchStride ∧ ((tasks j).cell.burst w).length ≤ l.burstStride

variable {w : ℕ} {tasks : ℕ → TypedBatch.Task} (room : l.Room mem w) (ar : l.Arenas mem w tasks)

include ar in
/-- A source address below scratch and outside the call table survives every task. -/
theorem below {i a : ℕ} (hi : i < l.before mem l.cells) (ha : a < l.scratch)
    (call : a < l.calls ∨ l.calls+3*l.cells ≤ a) : (tasks i).Outside w a := by
  obtain ⟨cr,sr,br⟩ := ar.starts i hi
  have hc := (global_spec l mem hi).1
  have := ar.scratch
  simp only [TypedBatch.Task.Outside,cr,sr,br,Layout.call]
  rcases call with h|h <;> exact ⟨Or.inl (by omega),Or.inl (by omega),by omega,by omega⟩

include ar room

/-- All reads of a later task survive every earlier packet, and all earlier published
output words survive every later task. No copies of unused stride cells are required. -/
theorem allocated : TypedBatch.Allocated w l.tasks (l.before mem l.cells) tasks := by
  have total := l.before_le mem l.cells
  constructor
  · intro i j hij hj a ha
    have hi := hij.trans hj
    rcases ha with h|h|h|⟨u,hu,h⟩
    · apply below l mem ar hi (by have := ar.table; omega)
      rcases room.ownerTasks with z|z
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    · have src := ar.descriptors j hj
      apply below l mem ar hi (by have := src.end_le; omega)
      rcases src.calls with z|z <;> omega
    · have src := ar.external j hj
      apply below l mem ar hi (by have := src.end_le; omega)
      rcases src.calls with z|z <;> omega
    · obtain ⟨end',apart⟩ := ar.chunks j hj u hu
      apply below l mem ar hi (by omega)
      rcases apart with z|z <;> omega
  · intro i hi k hk
    obtain ⟨cr,_,br⟩ := ar.starts i hi
    have hc := (global_spec l mem hi).1
    have := ar.calls; have := ar.scratch
    rw [cr,br,Layout.call]
    omega
  · intro i j hij hj a ha
    obtain ⟨ci,si,bi⟩ := ar.starts i (hij.trans hj)
    obtain ⟨cj,sj,bj⟩ := ar.starts j hj
    have ord := global_strict l mem hij hj
    have ciFit := (global_spec l mem (hij.trans hj)).1
    have cjFit := (global_spec l mem hj).1
    have wi := (ar.widths i (hij.trans hj)).2
    have wj := (ar.widths j hj).1
    have sjFit := Nat.mul_le_mul_left l.scratchStride (show globalCell l mem j+1 ≤ l.cells from cjFit)
    have ordered := Nat.mul_le_mul_left l.burstStride (show globalCell l mem i+1 ≤ globalCell l mem j from ord)
    simp only [Nat.mul_succ] at sjFit ordered
    have := ar.scratch; have := ar.calls
    simp only [bi,ci,Layout.call] at ha
    simp only [TypedBatch.Task.Outside,sj,bj,cj,Layout.call]
    rcases ha with h|h|h
    · exact ⟨Or.inr (by omega),Or.inl (by omega),by omega,by omega⟩
    · exact ⟨Or.inl (by omega),Or.inl (by omega),by omega,by omega⟩
    · exact ⟨Or.inl (by omega),Or.inl (by omega),by omega,by omega⟩

/-- Each native initializer obeys its local memory room conditions. -/
theorem task_room {i : ℕ} (hi : i < l.before mem l.cells) : (tasks i).cell.Room w := by
  have hc := (global_spec l mem hi).1
  obtain ⟨_,sr,br⟩ := ar.starts i hi
  obtain ⟨hp,hb⟩ := ar.widths i hi
  have ext := (ar.external i hi).end_le
  have desc := (ar.descriptors i hi).end_le
  have sFit := Nat.mul_le_mul_left l.scratchStride (show globalCell l mem i+1 ≤ l.cells from hc)
  have bFit := Nat.mul_le_mul_left l.burstStride (show globalCell l mem i+1 ≤ l.cells from hc)
  simp only [Nat.mul_succ] at sFit bFit
  have := ar.scratch; have := room.scratch; have := room.bursts
  refine ⟨?_,fun u hu => (ar.chunks i hi u hu).1.trans (by rw [sr]; omega),desc.trans (by rw [sr]; omega),
    Or.inl (ext.trans (by rw [sr]; omega)),Or.inl (by rw [sr,br]; omega),by omega,by rw [sr]; omega,
    by rw [br]; omega,by omega⟩
  by_contra! hn; have hw := Nat.eq_zero_of_le_zero hn; subst w
  have := room.frame
  norm_num at this

/-- Private packet preparation preserves all dispatch fields and every global owner word. -/
theorem control {pub : Arg → Word w} {after : Memory w} (hp : (pub 0).val=l.frame)
    (f : CellDispatch.Frame.ofMemory pub after=⟨l.team,l.calls,l.cells⟩) :
    TypedBatch.ControlLayout pub after tasks (l.before mem l.cells) := by
  constructor
  · intro j hj k hk
    have small : k < 112 := by simp at hk; omega
    have := room.outputs.1
    apply below l mem ar hj (by rw [hp]; have := ar.calls; omega) (Or.inl (by rw [hp]; omega))
  · intro j hj i hi
    rw [f] at hi ⊢
    obtain ⟨cj,sj,bj⟩ := ar.starts j hj
    have hc := (global_spec l mem hj).1
    have := ar.calls; have := ar.scratch
    change i < l.cells at hi
    simp only [CellDispatch.Frame.address,TypedBatch.Task.Outside,sj,bj,cj,Layout.call]
    refine ⟨Or.inl (by omega),Or.inl (by omega),?_,?_⟩ <;> omega

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskSupplement
section
/-! # Owned task rows for the actual sidecar-augmented private directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM CellSparse CellPacket CompactMachine

variable {Site : Type} (l : Layout) (mem : ℕ → ℕ) (p : ℕ → Placed Site)
variable (supp : ℕ → Supplement.Layout) (geom : ℕ → ℕ) (extra : ℕ → List Record)

/-- The actual typed task, after the four reserved descriptors have been patched. -/
noncomputable def augmented (j : ℕ) : TypedBatch.Task :=
  let c := globalCell l mem j
  ⟨Supplement.task (supp c) (l.atCell mem p c) (geom c) (extra c),l.call c⟩

/-- The private macro input includes exactly the genuine supplemental row list. -/
def augmentedInput (c : ℕ) : CellInput :=
  let q := l.atCell mem p c
  ⟨{q.directory with records := q.rows++extra c},q.privateWires,q.external⟩

private theorem supplemented_length (q : Placed Site) (a : Supplement.Layout) (g : ℕ) (xs : List Record) :
    (Supplement.task a q g xs).chunks.length=q.parts.length+3 := by
  simp only [Supplement.task,List.length_append,Supplement.prefixChunks,Packet.Source.chunks_length,
    Supplement.prefixParts,Supplement.tailChunks,List.length_cons,List.length_map,List.length_nil,Placed.parts,
    Packet.Source.plan,List.length_append]

/-- The actual native seven-word task already has the right descriptor range for
the patched packet. The reserve is three descriptors beyond the ordinary plan. -/
theorem augmented_stored {w : ℕ} (room : l.Room mem w) (after : Memory w) (hout : readings after=l.published mem)
    {j : ℕ} (hj : j < l.before mem l.cells) :
    let c := globalCell l mem j
    mem (l.sorted+l.padded+c) < mem (l.sorted+l.padded+(l.stops+c)) →
    mem (l.sorted+l.padded+(l.stops+c))-mem (l.sorted+l.padded+c)-1 = 3*((p c).parts.length+3) →
    mem (l.offsets+2*l.cables+c)+mem (l.tails+c)=(p c).external.length →
    (augmented l mem p supp geom extra j).Stored after l.tasks j := by
  intro c ord len ext
  apply stored_parameters l mem room after hout hj
  have end' : l.sorted+mem (l.sorted+l.padded+(l.stops+c)) =
      l.sorted+mem (l.sorted+l.padded+c)+1+3*((p c).parts.length+3) := by omega
  change l.row mem c=parameters ⟨Supplement.task (supp c) (l.atCell mem p c) (geom c) (extra c),l.call c⟩
  simp only [Layout.row,parameters,end',ext]
  rw [supplemented_length]
  rfl

/-- After the genuine prepass each owned global call points to the packet for its
augmented directory. Argument shape and its equality with the typed generator input
come from the physical supplemental chunk construction. -/
theorem augmented_placedRows {w n : ℕ} (pub : Arg → Word w) (after : Memory w)
    (hf : CellDispatch.Frame.ofMemory pub after=⟨l.team,l.calls,l.cells⟩)
    (owners : ∀ c < l.cells, readings after (l.call c)=l.owner mem c)
    (cap : ∀ j < l.before mem l.cells, ((augmented l mem p supp geom extra j).cell.burst w).length ≤ TeamScales.width n (1/2)) :
    TypedBatch.PlacedRows pub after (augmented l mem p supp geom extra) (l.before mem l.cells) n
      (augmentedInput l mem p extra) := by
  refine ⟨?_,cap⟩
  rw [hf]
  intro c hc own
  have ha : (CellDispatch.Frame.mk l.team l.calls l.cells).address c=l.call c := by
    simp [CellDispatch.Frame.address,Layout.call,Nat.add_comm,Nat.mul_comm]
  change readings after ((CellDispatch.Frame.mk l.team l.calls l.cells).address c)=l.team at own
  rw [ha,owners c hc] at own
  refine ⟨l.before mem c,l.before_strict mem hc own,?_⟩
  simp only [augmented,global_at l mem hc own,ha,true_and,augmentedInput]
  exact Supplement.payload_eq (supp c) _ (geom c) (extra c)

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskWindows
section
/-! # Explicit length-only allocation of the task producer's output windows

Given a common ceiling on all inputs, use consecutive arenas for the global
three-word calls, compact seven-word task table, unpacked scratch, and retained
bursts. The choice depends on the public dimensions and the worst-case sizes.
Only populated words count toward the execution budget.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM

/-- Place all task-produced outputs after the last input address. -/
def Layout.windows (l : Layout) (limit scratchWidth burstWidth : ℕ) : Layout :=
  { l with
    calls := limit
    tasks := limit+3*l.cells
    scratch := limit+3*l.cells+7*l.cells
    bursts := limit+3*l.cells+7*l.cells+scratchWidth*l.cells
    scratchStride := scratchWidth
    burstStride := burstWidth }

/-- End of the final length-only arena. -/
def Layout.windowsEnd (l : Layout) (limit scratchWidth burstWidth : ℕ) : ℕ :=
  limit+3*l.cells+7*l.cells+scratchWidth*l.cells+burstWidth*l.cells

/-- All read-only geometry, compact extent and header addresses lie in the lower input area. -/
structure Layout.InputBounds (l : Layout) (mem : ℕ → ℕ) (limit : ℕ) : Prop where
  /-- The machine frame and the entire 28-word allocation header fit below the ceiling. -/
  frames : l.frame+112 ≤ limit ∧ l.control+28 ≤ limit
  /-- Actual data arrays fit below the ceiling, and do not use the mutable count word of the frame. -/
  arrays : l.banks+2*l.cells ≤ limit ∧ l.offsets+2*l.cables+l.cells ≤ limit ∧
    l.tails+l.cells ≤ limit ∧ l.sorted+2*l.padded ≤ limit
  /-- The physical arrays begin after the machine frame. -/
  afterFrame : l.frame+112 ≤ l.banks ∧ l.frame+112 ≤ l.offsets ∧ l.frame+112 ≤ l.tails ∧ l.frame+112 ≤ l.sorted
  /-- True first and stop markers are within the returned inverse sort. -/
  markers : l.cells ≤ l.stops ∧ l.stops+l.cells ≤ l.padded
  /-- Physical permutation ranks are bounded by the padded descriptor sort. -/
  ranks : ∀ c < l.cells, mem (l.sorted+l.padded+c) < l.padded ∧
    mem (l.sorted+l.padded+(l.stops+c)) < l.padded
  /-- The transmitted canonical inputs and measured report bits fit the same ceiling. -/
  extents : ∀ c < l.cells, l.owner mem c=l.team → mem (l.offsets+2*l.cables+c)+mem (l.tails+c) ≤ limit

/-- The explicit allocation satisfies every address calculation and memory separation
condition of the real native task producer. -/
theorem windows_room (l : Layout) (mem : ℕ → ℕ) (limit sw bw w : ℕ)
    (h : l.InputBounds mem limit) (word : l.windowsEnd limit sw bw < 2^w) :
    (l.windows limit sw bw).Room mem w := by
  let q := l.windows limit sw bw
  have e := h.extents
  obtain ⟨ff,fc⟩ := h.frames
  obtain ⟨ab,ae,at',as'⟩ := h.arrays
  unfold Layout.windowsEnd at word
  refine ⟨by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega,
    by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega,
    by dsimp [Layout.windows]; omega,fun c hc own => (e c hc own).trans_lt (by omega),by dsimp [Layout.windows]; omega,
    by dsimp [Layout.windows]; omega,h.markers,h.ranks,by dsimp [Layout.windows]; omega,
    by dsimp [Layout.windows]; omega,?_,by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega⟩
  intro c hc a ha
  change c < l.cells at hc
  change l.inputAt c a at ha
  obtain ⟨lb,le,lt',ls⟩ := h.afterFrame
  have below : a < limit ∧ l.frame+90 < a := by
    rcases ha with h1|h1|h1|h1|h1|h1 <;> subst a <;> have := h.markers <;> omega
  change ¬((limit+3*l.cells ≤ a ∧ a < (limit+3*l.cells)+7*l.cells) ∨
    (∃ v < l.cells, a=limit+3*v) ∨ a=l.frame+90)
  rintro (ht|⟨v,hv,ha⟩|ha) <;> omega

/-- Within the explicit length-only windows the initializer fits, including arbitrary
true supplemental chunks, whenever each live source lies in the input area and its
actual output sizes obey the public stride bounds. -/
theorem windows_arenas (l : Layout) (mem : ℕ → ℕ) (limit sw bw w : ℕ) (tasks : ℕ → TypedBatch.Task)
    (starts : ∀ j < l.before mem l.cells,
      let c := globalCell l mem j
      (tasks j).callRow=limit+3*c ∧ (tasks j).cell.scratchBase=limit+3*l.cells+7*l.cells+sw*c ∧
      (tasks j).cell.burstBase=limit+3*l.cells+7*l.cells+sw*l.cells+bw*c)
    (desc : ∀ j < l.before mem l.cells, (tasks j).cell.descriptorBase+3*(tasks j).cell.chunks.length ≤ limit)
    (ext : ∀ j < l.before mem l.cells, (tasks j).cell.externalBase+(tasks j).cell.external.length ≤ limit)
    (src : ∀ j < l.before mem l.cells, ∀ u ∈ (tasks j).cell.chunks, u.endSource ≤ limit)
    (size : ∀ j < l.before mem l.cells, (tasks j).cell.payload.length ≤ sw ∧
      ((tasks j).cell.burst w).length ≤ bw) :
    (l.windows limit sw bw).Arenas mem w tasks := by
  let q := l.windows limit sw bw
  have before (i : ℕ) : q.before mem i=l.before mem i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Layout.before,ih]; rfl
  have total : q.before mem q.cells=l.before mem l.cells := before l.cells
  have order (j : ℕ) (hj : j < l.before mem l.cells) : globalCell q mem j=globalCell l mem j := by
    obtain ⟨hc,own,rk⟩ := global_spec l mem hj
    have h := global_at q mem (c := globalCell l mem j) hc own
    rw [before,rk] at h
    exact h
  refine ⟨by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega,le_rfl,?_,?_,?_,?_,fun j hj => size j (total ▸ hj)⟩
  · intro j hj
    change _ = q.call (globalCell q mem j) ∧ _ = q.scratch+q.scratchStride*globalCell q mem j ∧
      _=q.bursts+q.burstStride*globalCell q mem j
    rw [order j (total ▸ hj)]
    exact starts j (total ▸ hj)
  · intro j hj; have d := desc j (total ▸ hj)
    exact ⟨d.trans (by dsimp [Layout.windows]; omega),Or.inl d⟩
  · intro j hj; have d := ext j (total ▸ hj)
    exact ⟨d.trans (by dsimp [Layout.windows]; omega),Or.inl d⟩
  · intro j hj u hu; have d := src j (total ▸ hj) u hu
    exact ⟨d.trans (by dsimp [Layout.windows]; omega),Or.inl d⟩

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAFiniteScalarMemory
section
/-! # Live scalar suffixes after signed packet construction

All task headers, exterior words and tail widths precede the reusable scratch
arena. The signed validators publish only to their own argument fields.
The subsequent finite-field suffix packs therefore recover the actual claims
of each checked cell from the same shared memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM Packing.Directory.ISA TypedTaskBuilder

variable {w : ℕ}

/-- A scalar pack does not touch an address below every task's scratch interval. -/
theorem written_below (m : Memory w) (rows : ℕ → Row) (i a : ℕ)
    (below : ∀ k < i, a < (rows k).task.cell.scratchBase) : written m rows i a = m a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [written,Row.image,putWords_outside _ _ _ _ (.inl (below i (Nat.lt_succ_self _)))]
    exact ih (fun j h => below j (Nat.lt_succ_of_lt h))

/-- Reusing a signed task's scratch arena leaves enough words to pack its checked
tail. This also holds for a cell with zero report bits. -/
theorem Row.pack_le (r : Row) (hw : 2 ≤ w) (bank : r.task.cell.external=r.supplied++r.claims) :
    (r.words w).length ≤ r.task.cell.payload.length := by
  rw [Row.words,CompactFrame.length_pack,←CompactFrame.wordCount,CompactFrame.wordCount_terminator (by omega)]
  have div : (2*r.claims.length)/w ≤ r.claims.length := by
    calc _ ≤ (w*r.claims.length)/w := Nat.div_le_div_right (Nat.mul_le_mul_right _ hw)
         _ = _ := Nat.mul_div_cancel_left _ (by omega)
  simp only [CellPacket.Task.payload,CellPacket.envelope,RationalHitting.StackLanguage.codeWord_length,bank,List.length_append]
  omega

variable (l : Layout) (publicMem : ℕ → ℕ) (rows : ℕ → Row)

/-- The exterior inputs, actual counts, and native task rows survive the complete
signed preparation and all earlier scalar scratch stores. -/
theorem live {original : Memory w} (room : l.Room publicMem w) (ar : l.Arenas publicMem w (fun j => (rows j).task))
    (tailRange : l.SourceRange l.tails l.cells)
    (ids : ∀ i < l.before publicMem l.cells, (rows i).cell=globalCell l publicMem i)
    (stored : ∀ i < l.before publicMem l.cells, (rows i).task.Stored original l.tasks i)
    (data : ∀ i < l.before publicMem l.cells, (rows i).task.cell.Stored original)
    (bank : ∀ i < l.before publicMem l.cells, (rows i).task.cell.external=(rows i).supplied++(rows i).claims)
    (tail : ∀ i < l.before publicMem l.cells, (original (l.tails+(rows i).cell)).val=(rows i).claims.length) :
    let count := l.before publicMem l.cells
    let after := TypedBatch.written original (fun j => (rows j).task) count
    ∀ i < count, Stored (rows i) (written after rows i) l.tasks l.calls l.tails i ∧ Fits (rows i) w l.tails := by
  intro count after i hi
  let r := rows i
  have global : r.cell < l.cells := by rw [show r.cell = _ from ids i hi]; exact (global_spec l publicMem hi).1
  have count_le : count ≤ l.cells := l.before_le publicMem l.cells
  have keep (a : ℕ) (below : a < l.scratch) (apart : a < l.calls ∨ l.calls+3*l.cells ≤ a) :
      written after rows i a = original a := by
    rw [written_below after rows i a (fun j hj => by
      have sr := (ar.starts j (hj.trans hi)).2.1
      change (rows j).task.cell.scratchBase = _ at sr
      omega)]
    exact TypedBatch.preserve original (fun j => (rows j).task) (i:=0) (Nat.zero_le _) a
      (fun j _ hj => TypedTaskBuilder.below l publicMem ar hj below apart)
  have header (k : ℕ) (hk : k < 7) : written after rows i (l.tasks+7*i+k)=original (l.tasks+7*i+k) := by
    apply keep
    · have h := ar.table; omega
    · rcases room.ownerTasks with z|z <;> omega
  have ext := ar.external i hi
  change l.SourceRange r.task.cell.externalBase r.task.cell.external.length at ext
  have len := congrArg List.length (bank i hi)
  change r.task.cell.external.length = (r.supplied++r.claims).length at len
  rw [List.length_append] at len
  have cellRoom := task_room l publicMem room ar hi
  change r.task.cell.Room w at cellRoom
  have st := stored i hi
  change r.task.Stored original l.tasks i at st
  have tbase := (ar.starts i hi).2.1
  change r.task.cell.scratchBase = _ at tbase
  have hw : 2 ≤ w := by
    by_contra! h
    have hf := room.frame
    have p := Nat.pow_le_pow_right (show 0 < 2 by decide) (show w ≤ 1 by omega)
    norm_num at p
    omega
  have q := r.pack_le hw (bank i hi)
  change Stored r (written after rows i) l.tasks l.calls l.tails i ∧ Fits r w l.tails
  constructor
  · constructor
    · unfold TypedBatch.Task.Stored at st ⊢
      simp only [show written after rows i (l.tasks+7*i) = original (l.tasks+7*i) from header 0 (by decide),
        header 1 (by decide),header 2 (by decide),header 3 (by decide),header 4 (by decide),
        header 5 (by decide),header 6 (by decide)]
      exact st
    · exact (ar.starts i hi).1.trans (congrArg (l.call ·) (ids i hi).symm)
    · rw [keep _ (by have := tailRange.end_le; omega) (by rcases tailRange.calls with h|h <;> omega)]
      exact tail i hi
    · exact bank i hi
    · have bits := r.source original (bank i hi) (data i hi).external
      intro k hk
      have small := ext.end_le
      change (written after rows i (r.task.cell.externalBase+r.supplied.length+k)).val = _
      rw [keep _ (by omega) (by rcases ext.calls with h|h <;> omega)]
      exact bits _ hk
  · have sFit := cellRoom.sourceFit
    have dst := cellRoom.scratchFit
    have extEnd := ext.end_le
    refine ⟨by have := room.tails; omega,?_,?_,?_,?_,?_⟩
    · change r.task.cell.externalBase+r.supplied.length < 2^w; omega
    · change r.task.cell.externalBase+r.supplied.length+r.claims.length ≤ 2^w; omega
    · exact (Nat.add_le_add_left q _).trans dst.le
    · omega
    · left; change r.task.cell.externalBase+r.supplied.length+r.claims.length ≤ r.task.cell.scratchBase; omega

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAFiniteScalarPrepared
section
/-! # Finite-field suffix execution in the actual validator output memory

Only live header words, the preceding signed tasks' original source data and
the ordinary arena layout are needed. The second call at each cell uses at most
the first call's word budget and adds linear work in the actual reported bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM TypedTaskBuilder FiniteScalarRounds FiniteScalarLibrary

/-- The second burst is at most the first cell-validator burst, even on an empty tail. -/
theorem Row.burst_le {w : ℕ} (r : Row) (hw : 0 < w) (bank : r.task.cell.external=r.supplied++r.claims) :
    (r.words w).length ≤ (r.task.cell.burst w).length := by
  have len (xs : List Bool) : (CompactFrame.pack w xs).length = (2*xs.length)/w+1 := by
    rw [CompactFrame.length_pack,← CompactFrame.wordCount,CompactFrame.wordCount_terminator hw]
  rw [Row.words,CellPacket.Task.burst,len,len]
  apply Nat.succ_le_succ
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  simp [CellPacket.Task.payload,CellPacket.envelope,bank]
  omega

/-- The per-team charge of the suffix consists of fixed overhead per local cell and
one linear scan of the true checked bits. -/
theorem charge_le {w : ℕ} (rows : ℕ → Row) (count : ℕ) (hw : 0 < w) :
    setup.slots+(∑ j ∈ Finset.range count, ((rows j).cost w+1))+1 ≤
      setup.slots+1+(locate.slots+CompactWrite.setup.slots+FiniteScalarCall.count.slots+6)*count +
        (CompactWrite.step.slots+3)*(∑ j ∈ Finset.range count, (rows j).claims.length) := by
  let C := locate.slots+CompactWrite.setup.slots+FiniteScalarCall.count.slots+6
  let D := CompactWrite.step.slots+3
  have bound (j : ℕ) : (rows j).cost w+1 ≤ C+D*(rows j).claims.length := by
    have q : ((rows j).words w).length ≤ 2*(rows j).claims.length+1 := by
      rw [Row.words,CompactFrame.length_pack,← CompactFrame.wordCount,CompactFrame.wordCount_terminator hw]
      exact Nat.succ_le_succ (Nat.div_le_self ..)
    dsimp [Row.cost,C,D]
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have all := Finset.sum_le_sum (s:=Finset.range count) (fun j _ => bound j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum] at all
  change _ ≤ setup.slots+1+C*count+D*(∑ j ∈ Finset.range count, (rows j).claims.length)
  rw [Nat.mul_comm C count]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
  omega

/-- A physically prepared finite team executes the scalar correction on the exact
reported words that survived the signed validators. Its accepting path is unique,
its field returns are the original multipliers, and all actual resources fit the
signed argument cap plus the stated linear suffix cost. -/
theorem prepared_field {Q : Type} {w m fuel n : ℕ} (F : Type*) [Field F] [Fintype F]
    (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth) (old : FieldProcessor.Returns Q (Option Bool) F m 8)
    (pub : Arg → Word w) (s : Bank w) (original : Memory w) (l : Layout) (publicMem : ℕ → ℕ)
    (rows : ℕ → Row) (d : ℕ → ℕ) (claim : (i : ℕ) → Index F → Fin (d i) → Bool)
    (hp : (pub 0).val=l.frame) (fields : l.Fields (readings original))
    (width : (original (l.frame+30)).val=w) (len : (original (l.frame+90)).val=l.before publicMem l.cells)
    (room : l.Room publicMem w) (ar : l.Arenas publicMem w (fun j => (rows j).task))
    (headerRange : l.SourceRange l.control 8) (tailRange : l.SourceRange l.tails l.cells)
    (ids : ∀ i < l.before publicMem l.cells, (rows i).cell=globalCell l publicMem i)
    (stored : ∀ i < l.before publicMem l.cells, (rows i).task.Stored original l.tasks i)
    (data : ∀ i < l.before publicMem l.cells, (rows i).task.cell.Stored original)
    (bank : ∀ i < l.before publicMem l.cells, (rows i).task.cell.external=(rows i).supplied++(rows i).claims)
    (tail : ∀ i < l.before publicMem l.cells, (original (l.tails+(rows i).cell)).val=(rows i).claims.length)
    (streamAt : ∀ i < l.before publicMem l.cells, (rows i).claims=stream F (claim i))
    (clock : ∀ i < l.before publicMem l.cells, 2*d i*Fintype.card F < fuel)
    (cap : ∀ i < l.before publicMem l.cells, ((rows i).task.cell.burst w).length ≤ TeamScales.width n (1/2)) :
    let mac := TeamSiteEvents.macros (combine F lib) fuel
    let count := l.before publicMem l.cells
    let after := TypedBatch.written original (fun j => (rows j).task) count
    ∃ es t, Runs pub mac code s after es t (written after rows count) ∧
      TeamContraction.Within (setup.slots+1+(locate.slots+CompactWrite.setup.slots+FiniteScalarCall.count.slots+6)*count +
        (CompactWrite.step.slots+3)*(∑ j ∈ Finset.range count, (rows j).claims.length)) (TeamScales.width n (1/2)) (n^25) es ∧
      bursts es = (List.range count).map (fun j => (rows j).event w) ∧
      (bursts es).map (FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel) =
        (List.range count).map (fun j => some (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (claim j i)))) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ gs v mu, Runs pub mac code s after gs v mu → gs=es ∧ v=t ∧ mu=written after rows count := by
  intro mac count after
  have keep (a : ℕ) (below : a < l.scratch) (apart : a < l.calls ∨ l.calls+3*l.cells ≤ a) :
      after a = original a :=
    TypedBatch.preserve original _ (i:=0) (Nat.zero_le _) a (fun j _ hj => TypedTaskBuilder.below l publicMem ar hj below apart)
  have frame (k : ℕ) (hk : k < 112) : after ((pub 0).val+k)=original (l.frame+k) := by
    rw [hp]
    apply keep
    · have := room.outputs.1; have := ar.calls; omega
    · left; have := room.outputs.1; omega
  have control : (after ((pub 0).val+92)).val=l.control := (congrArg Fin.val (frame 92 (by decide))).trans fields.outer.2.2.2.2.2.2.2
  have tailWord : (after ((after ((pub 0).val+92)).val+7)).val=l.tails := by
    rw [control,keep _ (by have := headerRange.end_le; omega) (by rcases headerRange.calls with h|h <;> omega)]
    exact fields.header.2.2.2.2.2.2.2
  have liveRows := live l publicMem rows room ar tailRange ids stored data bank tail
  have fits : (pub 0).val+92 < 2^w := by rw [hp]; have := room.frame; omega
  have hw : 0 < w := by cases w with
    | zero => simp at fits
    | succ w => exact Nat.zero_lt_succ w
  obtain ⟨es,t,run,cost,events,vals,clean,unique⟩ := field_run F lib old pub s after rows d claim fits
    ((congrArg Fin.val (frame 30 (by decide))).trans width)
    ((congrArg Fin.val (frame 89 (by decide))).trans fields.outer.2.2.2.2.2.2.1)
    ((congrArg Fin.val (frame 90 (by decide))).trans len)
    ((congrArg Fin.val (frame 14 (by decide))).trans fields.outer.2.2.1)
    (by rw [control]; have := room.control; omega) tailWord
    (by have := room.tasks; have := l.before_le publicMem l.cells; omega)
    (fun i hi => (liveRows i hi).1) (fun i hi => (liveRows i hi).2) streamAt clock
  refine ⟨es,t,run,⟨cost.trans (charge_le rows count hw),?_,?_⟩,events,vals,clean,unique⟩
  · intro e he
    by_cases b : isBurst e
    · have mem : e ∈ bursts es := List.mem_filter.mpr ⟨he,b⟩
      rw [events] at mem
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      have h := List.mem_range.mp hi
      exact ((rows i).burst_le hw (bank i h)).trans (cap i h)
    · cases ha : e.action with
      | ordinary a => simp [TeamTranscript.Action.extra]
      | burst a q => simp [isBurst,ha] at b
  · intro e he
    rw [(clean _ he).1]
    exact Nat.zero_le _

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryDescriptors
section
/-! # Three addressed fields for each sparse cell chunk

Public chunks use the returned positions of the first and last words of their
own section. Original boxes use the independently computed site delivery pointer.
Filtering these descriptors by cell gives the exact native chunk table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open Packing.Word RoutingISA.CellPacket CellSparse CellSparse.Packet.Source

/-- Source-word references of a public block, or the upstream absolute received-slot
operand of an original box. Neither alternative contains private factor bytes. -/
inductive Reference (N : ℕ) (E : Type*) where
  | words (first last : Fin N)
  | site (slot : E)
  | blank

variable {C N p d k w : ℕ} {E S : Type*}

-- Only the finite source ordinal is used in the public chunk expressions.
/-- A reference generates exactly three output words for the native dispatcher. -/
def Reference.fields (fit : C+N+C ≤ 2^p) (dest H : ℕ) :
    Reference N E → Fin 3 → WidthExpr (E ⊕ Fin (2^p))
  | .words first last => publicDescriptor dest (Markers.dataRow fit first) (Markers.dataRow fit last)
  | .site slot => privateDescriptor slot H
  | .blank => fun _ => .const 0

/-- Concrete three words read by a cell, obtained by evaluating the public
expressions. -/
def Reference.values (fit : C+N+C ≤ 2^p) (dest H : ℕ) (oper : E ⊕ Fin (2^p) → ℕ)
    (ref : Reference N E) : List ℕ := List.ofFn fun j => ((ref.fields fit dest H) j).eval oper

private theorem values_words (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (oper : E ⊕ Fin (2^p) → ℕ) (a b : Fin N) :
    (Reference.words a b).values fit dest H oper =
      [0,dest+oper (.inr (Markers.dataRow fit a)),
       oper (.inr (Markers.dataRow fit b))-oper (.inr (Markers.dataRow fit a))+1] := by
  simp [Reference.values,List.ofFn_succ,Reference.fields,publicDescriptor,addressExpr,extentExpr,
    WidthExpr.eval,Op.apply]

private theorem values_site (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (oper : E ⊕ Fin (2^p) → ℕ) (slot : E) :
    (Reference.site slot).values fit dest H oper = [1,oper (.inl slot),H] := by
  simp [Reference.values,List.ofFn_succ,Reference.fields,privateDescriptor,WidthExpr.eval]

/-- An unused reserved descriptor is a triple of zeros before the local tally scan. -/
theorem Reference.values_blank (fit : C+N+C ≤ 2^p) (dest H : ℕ) (oper : E ⊕ Fin (2^p) → ℕ) :
    (Reference.blank : Reference N E).values fit dest H oper = [0,0,0] := by
  simp [Reference.values,List.ofFn_succ,Reference.fields,WidthExpr.eval]

/-- Word-size checks for every descriptor field and each of its intermediates.
The same check works before selecting any private values or actual permutation. -/
theorem Reference.fits (fit : C+N+C ≤ 2^p) (dest H : ℕ) (up : Columns p d k w E → Bool)
    (π : Equiv.Perm (Fin (2^p))) (ref : Reference N E) (i : Fin 3)
    (endFit : dest+2^p < 2^w) (headerFit : H < 2^w) (one : 1 < 2^w) :
    (ref.fields fit dest H i).Fits w (operands up π) := by
  have hw : w ≠ 0 := by rintro rfl; simp at one
  cases ref with
  | words a b =>
    have ha := (π.symm (Markers.dataRow fit a)).isLt
    have hb := (π.symm (Markers.dataRow fit b)).isLt
    fin_cases i <;> simp [Reference.fields,publicDescriptor,addressExpr,extentExpr,
      WidthExpr.Fits,WidthExpr.eval,Op.apply,operands,hw] <;> omega
  | site s =>
    have hs := ParseBatchSort.value_lt (fun j : Fin w => up (.inr (.inr (.inl (s,j)))))
    fin_cases i <;> simp [Reference.fields,privateDescriptor,WidthExpr.Fits,operands,hw,hs,headerFit]
  | blank => exact Nat.two_pow_pos _

/-- Source references certify the first/last *raw* word at each public prefix.
The site clause checks an individual geometry slot operand. The private body
remains wholly absent from the reference and from all its address arithmetic. -/
inductive Links {Site : Type} (owner : Fin N → Fin C) (c : Fin C) (arg : E → ℕ)
    (slot : Site → ℕ) : ℕ → List (CellSparse.Packet.Source.Part Site) → List (Reference N E) → Prop
  | nil (pos) : Links owner c arg slot pos [] []
  | words {pos : ℕ} {xs : List ℕ} {ps : List (CellSparse.Packet.Source.Part Site)} {refs : List (Reference N E)}
      (a b : Fin N) (nonempty : 0 < xs.length)
      (firstOwner : owner a = c) (lastOwner : owner b = c)
      (first : (((List.finRange N).take a.val).filter fun t => decide (owner t = c)).length = pos)
      (last : (((List.finRange N).take b.val).filter fun t => decide (owner t = c)).length = pos+xs.length-1)
      (rest : Links owner c arg slot (pos+xs.length) ps refs) :
      Links owner c arg slot pos (.publicWords xs :: ps) (.words a b :: refs)
  | site {pos : ℕ} {ps : List (CellSparse.Packet.Source.Part Site)} {refs : List (Reference N E)} (j : Site) (s : E)
      (pointer : arg s = slot j) (rest : Links owner c arg slot pos ps refs) :
      Links owner c arg slot pos (.original j :: ps) (.site s :: refs)

/-- All addresses and lengths in the three-word array coincide with the native
typed source plan, including the variable cell-wide record tail. -/
theorem Links.descriptors {Site : Type} {owner : Fin N → Fin C} {c : Fin C} {arg : E → ℕ}
    {slot : Site → ℕ} {pos : ℕ} {ps : List (CellSparse.Packet.Source.Part Site)} {refs : List (Reference N E)}
    (h : Links owner c arg slot pos ps refs) (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (fs : Site → List Factor) (π : Equiv.Perm (Fin (2^p)))
    (sorted : Monotone fun i => 2*Markers.key owner (Markers.row C N (π i).val)*2^p+(π i).val) :
    refs.flatMap (Reference.values fit dest H (Sum.elim arg (fun i => (π.symm i).val))) =
      RoutingISA.CellPacket.descriptors
        (chunks slot H fs (dest+(π.symm (Markers.start fit c)).val+1+pos) ps) := by
  induction h with
  | nil => rfl
  | @words pos xs ps refs a b nonempty firstOwner lastOwner first last rest ih =>
    have ha := (Markers.rank_prefix fit owner c π sorted a firstOwner).trans (congrArg (_ + ·) first)
    have hb := (Markers.rank_prefix fit owner c π sorted b lastOwner).trans (congrArg (_ + ·) last)
    simp only [List.flatMap_cons,values_words,Sum.elim_inr,chunks,RoutingISA.CellPacket.descriptors,
      List.cons_append,List.nil_append,Chunk.descriptor,ha,hb] at ih ⊢
    rw [ih]
    have length_eq (r : ℕ) : r+1+(pos+xs.length-1)-(r+1+pos)+1 = xs.length := by omega
    rw [length_eq]
    simp only [Nat.add_assoc]
  | site j s pointer rest ih =>
    simp only [List.flatMap_cons,values_site,Sum.elim_inl,pointer,chunks,
      RoutingISA.CellPacket.descriptors,List.cons_append,List.nil_append,Chunk.descriptor] at ih ⊢
    rw [ih]

/-- Global sparse descriptor source rows. Triples are adjacent in raw order and
receive the common runtime owner of their part. -/
def descriptorRows (parts : List (Fin C × Reference N E)) (fit : C+N+C ≤ 2^p) (dest H : ℕ) :
    List (Fin C × WidthExpr (E ⊕ Fin (2^p))) :=
  parts.flatMap fun z => (List.ofFn (z.2.fields fit dest H)).map (fun e => (z.1,e))

/-- The padded sort reserves exactly three live input words per source part. -/
theorem descriptorRows_length (parts : List (Fin C × Reference N E)) (fit : C+N+C ≤ 2^p) (dest H : ℕ) :
    (descriptorRows parts fit dest H).length = 3*parts.length := by
  induction parts with
  | nil => rfl
  | cons hd tl ih => simp [descriptorRows] at ih ⊢; omega

/-- Stable selection keeps all three words of each part and no field from other
cells, even if several parts reference the same static payload. -/
theorem select_descriptors (parts : List (Fin C × Reference N E)) (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (oper : E ⊕ Fin (2^p) → ℕ) (c : Fin C) :
    ((descriptorRows parts fit dest H).filter (fun v => decide (v.1 = c))).map
      (fun v => v.2.eval oper) =
      ((parts.filter (fun v => decide (v.1 = c))).map Prod.snd).flatMap (Reference.values fit dest H oper) := by
  induction parts with
  | nil => rfl
  | cons z ps ih =>
    by_cases eqn : z.1 = c <;>
      simp [descriptorRows,List.ofFn_succ,Reference.values,eqn] at ih ⊢ <;> exact ih

end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryExecute
section
/-! # Simultaneous physical public-word and descriptor arrays

Executing the one advised geometry gate table writes the original-word and chunk
directory intervals. The first sort's returned ranks are the real inputs to address
arithmetic in the second sort. Both kinds of section can be empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding Packing.Word
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E : Type*} [Fintype σ] [Fintype E] {p d k w u : ℕ}

/-- The descriptor sort's dense region directly follows the public words and ranks. -/
def descriptorBank (dest p : ℕ) : ℕ := dest+(2^p+2^p)

set_option maxRecDepth 4500 in
/-- Native execution from the actual geometry stripes returns both compact arrays at
their computed addresses, together with the unique trace and full serialization charge. -/
theorem execute_directory (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w) (f : BroadcastFrame)
    (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout)
    (base start : ℕ) (src : Fin u → ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val) (hp : 2^p ≤ 2^w) (hd : 2^d ≤ 2^w) :
    let g := joint source expr
    let t := compile g pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let up := source.eval input
    let raw := fun i => up (.inl i)
    let key := fun (i : Fin (2^d)) => value fun j => up (.inr (.inl (i,j)))
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    up (.inr (.inr (.inr ()))) = true →
    (∀ (π : Equiv.Perm (Fin (2^p))) i, (expr i).Fits w (operands up π)) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)),
      Runs pub mac reconstruct s m es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Monotone (fun i => 2*Stable.key raw (π i)*2^p+(π i).val) ∧
      (∀ i, readings mz (l.dest+(2^p+i.val)) = (π.symm i).val) ∧
      (∀ lo hi : Fin (2^p), Stable.key raw lo = Stable.key raw hi →
        (sectionRange (readings mz) l.dest lo hi).2 = (inside (Stable.key raw) lo hi).length ∧
        WordsAt (readings mz) (sectionRange (readings mz) l.dest lo hi).1
          ((inside (Stable.key raw) lo hi).map (Stable.weight raw))) ∧
      (∀ lo hi : Fin (2^d), key lo = key hi →
        (sectionRange (readings mz) (descriptorBank l.dest p) lo hi).2 = (inside key lo hi).length ∧
        WordsAt (readings mz) (sectionRange (readings mz) (descriptorBank l.dest p) lo hi).1
          ((inside key lo hi).map fun i => (expr i).eval (operands up π))) ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro g t input up raw key layout physical valid safe
  have accepted : g.eval input (.inr ()) = true := (joint_valid ..).trans valid
  obtain ⟨es,z,mz,run,ticks,output,unique⟩ :=
    (frame_execute pub mac s m f a L P l base start src g pins x fit space layout physical).2 accepted
  obtain ⟨π,rk,wp,rp,hdesc⟩ := joint_values source expr input hp hd
  obtain ⟨τ,rd,wd,rt⟩ := hdesc (safe π)
  have mem (r : Bank p ⊕ Bank d) : readings mz (l.dest+(outputIndex r).val) =
      value (fun j => g.eval input (.inl (outputIndex r,j))) := by
    rw [readings,output]
    exact Nat.mod_eq_of_lt (value_lt _)
  have pos (i : Fin (2^p)) : readings mz (l.dest+(2^p+i.val)) = (π.symm i).val :=
    (mem (.inl (.inr i))).trans (rp i)
  refine ⟨es,z,mz,π,run,ticks,rk,pos,fun lo hi same => range_read _ _ _ l.dest π rk
    (fun i => (mem (.inl (.inl i))).trans (wp i)) pos lo hi same,fun lo hi same => ?_,unique⟩
  apply range_read key _ _ (descriptorBank l.dest p) τ rd _ _ lo hi same
  · intro i
    simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,Sum.map_inl,
      finSumFinEquiv_apply_right,finSumFinEquiv_apply_left,Fin.val_natAdd,Fin.val_castAdd] using
      (mem (.inr (.inl i))).trans (wd i)
  · intro i
    simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,
      Fin.val_natAdd] using (mem (.inr (.inr i))).trans (rt i)

end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySchema
section
/-! # Physical row numbering and wiring of both geometry sort inputs

The shared source frame supplies per-word cell and payload pins, a current cell key
for each chunk and the ordinary geometry operand pins. The fixed pin map inserts
all public markers and padding, fans each chunk key to its three adjacent raw rows,
and preserves the numerical geometry operands used by private-slot descriptors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open VPVNP.VerifierNetwork PackedHistogram ParseBatchSort ParseBatchCounts Packing.Word

/-- Live source fields before inserting sort markers and power-of-two padding. -/
abbrev Pins (N M k w : ℕ) (E : Type*) :=
  (Fin N × (Fin k ⊕ Fin w)) ⊕ ((Fin M × Fin k) ⊕ ((E × Fin w) ⊕ Unit))

/-- Fixed raw ordering of the three fields of all source descriptors. -/
def coords (M : ℕ) : List (Fin M × Fin 3) :=
  (List.finRange M).flatMap fun i => [(i,0),(i,1),(i,2)]

/-- Exactly three sortable scalar words per chunk. -/
theorem coords_length (M : ℕ) : (coords M).length = 3*M := by
  have h (xs : List (Fin M)) :
      (xs.flatMap fun i => ([(i,0),(i,1),(i,2)] : List (Fin M × Fin 3))).length = 3*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons,ih]; omega
  simpa [coords] using h (List.finRange M)

variable {C N M p d k w : ℕ} {E σ : Type*} [Fintype σ] [Fintype E]

private noncomputable def natBit (n : ℕ) (j : Fin k) := (numberWords k).symm (Fin.ofNat (2^k) n) j

private noncomputable def keyPin {T : Type*} {n : ℕ}
    (wire : Fin n → Fin k → T) (r : Markers.Row C n) (j : Fin k) : Expr T :=
  match r with
  | .start c | .stop c => .const (natBit c.val j)
  | .data i => .input (wire i j)
  | .pad => .const (natBit C j)

private def valuePin {T : Type*} {n : ℕ}
    (wire : Fin n → Fin w → T) (r : Markers.Row C n) (j : Fin w) : Expr T :=
  match r with
  | .data i => .input (wire i j)
  | _ => .const false

private noncomputable def field (C N M p d k w : ℕ) (E : Type*) :
    Columns p d k w E → Expr (Pins N M k w E)
  | .inl (i,.inl j) => keyPin (fun a b => .inl (a,.inl b)) (Markers.row C N i.val) j
  | .inl (i,.inr j) => valuePin (fun a b => .inl (a,.inr b)) (Markers.row C N i.val) j
  | .inr (.inl (i,j)) => keyPin (fun z b => .inr (.inl (((coords M)[z.val]).1,b)))
      (Markers.row C (coords M).length i.val) j
  | .inr (.inr x) => .input (.inr (.inr x))

/-- Every source pin is selected wire the actual upstream frame or hardwired to a
single constant bit. Dynamic ownership never changes the circuit or its row count. -/
noncomputable def source (C p d : ℕ) (upstream : Frame σ (Pins N M k w E)) : Frame σ (Columns p d k w E) :=
  upstream.step (field C N M p d k w E)

/-- The descriptor expression in a physical raw lane. The empty cells still have
markers and holes, which carry zero payload. -/
def expression (C d : ℕ) (fit : C+N+C ≤ 2^p) (dest H : ℕ) (ref : Fin M → Reference N E)
    (r : Fin (2^d)) : WidthExpr (E ⊕ Fin (2^p)) :=
  match Markers.row C (coords M).length r.val with
  | .data i => let z := (coords M)[i.val]; (ref z.1).fields fit dest H z.2
  | _ => .const 0

private theorem keyPin_value {T : Type*} {n : ℕ} (wire : Fin n → Fin k → T) (x : T → Bool)
    (owner : Fin n → Fin C) (correct : ∀ i, value (x ∘ wire i) = (owner i).val)
    (r : Markers.Row C n) (fit : C < 2^k) :
    wordValue x (keyPin wire r) = Markers.key owner r := by
  cases r with
  | start c | stop c => simp [wordValue,keyPin,Markers.key,natBit,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
      Nat.mod_eq_of_lt (c.isLt.trans fit)]
  | data i => exact correct i
  | pad => simp [wordValue,keyPin,Markers.key,natBit,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,Nat.mod_eq_of_lt fit]

private theorem valuePin_value {T : Type*} {n : ℕ} (wire : Fin n → Fin w → T) (x : T → Bool)
    (r : Markers.Row C n) : wordValue x (valuePin wire r) = Markers.word (fun i => value (x ∘ wire i)) r := by
  have zero (b : ℕ) : value (fun _ : Fin b => false) = 0 := by induction b <;> simp_all [value]
  cases r <;> simp [valuePin,wordValue,Markers.word,Function.comp_def,
    BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,zero]

/-- Values of the raw words, dynamic keys and retained physical slot operands in
the two geometry sorts. The only semantic inputs concern the actual upstream
pins of the original site and chunk keys. -/
theorem source_values (upstream : Frame σ (Pins N M k w E)) (x : σ → Bool)
    (wordOwner : Fin N → Fin C) (partOwner : Fin M → Fin C) (fit : C < 2^k)
    (pw : ∀ i, value (fun j => upstream.eval x (.inl (i,.inl j))) = (wordOwner i).val)
    (pr : ∀ i, value (fun j => upstream.eval x (.inr (.inl (i,j)))) = (partOwner i).val) :
    let z := (source C p d upstream).eval x
    let raw := fun i => z (.inl i)
    let word := fun i => value fun j => upstream.eval x (.inl (i,.inr j))
    (∀ i, Stable.key raw i = Markers.key wordOwner (Markers.row C N i.val)) ∧
    (∀ i, Stable.weight raw i = Markers.word word (Markers.row C N i.val)) ∧
    (∀ i : Fin (2^d), value (fun j => z (.inr (.inl (i,j)))) =
      Markers.key (fun q => partOwner ((coords M)[q.val]).1) (Markers.row C (coords M).length i.val)) ∧
    ∀ y, z (.inr (.inr y)) = upstream.eval x (.inr (.inr y)) := by
  intro z raw word
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun y => ?_⟩
  · simpa only [Stable.key,raw,z,source,Frame.step_eval,field,wordValue] using
      keyPin_value (fun a b => .inl (a,.inl b)) (upstream.eval x) wordOwner pw (Markers.row C N i.val) fit
  · simpa only [Stable.weight,raw,z,source,Frame.step_eval,field,wordValue,word,Function.comp_def] using
      valuePin_value (fun a b => .inl (a,.inr b)) (upstream.eval x) (Markers.row C N i.val)
  · simpa only [z,source,Frame.step_eval,field,wordValue] using
      keyPin_value (fun q b => .inr (.inl (((coords M)[q.val]).1,b))) (upstream.eval x)
        (fun q => partOwner ((coords M)[q.val]).1) (fun q => pr _) (Markers.row C (coords M).length i.val) fit
  · simp [z,source,field,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

omit [Fintype E] in
/-- Every raw row expression fits before knowing the first sorting permutation. -/
theorem expression_fits (fit : C+N+C ≤ 2^p) (dest H : ℕ) (ref : Fin M → Reference N E)
    (up : Columns p d k w E → Bool) (π : Equiv.Perm (Fin (2^p))) (r : Fin (2^d))
    (space : dest+2^p < 2^w) (header : H < 2^w) (one : 1 < 2^w) :
    (expression C d fit dest H ref r).Fits w (operands up π) := by
  unfold expression
  cases Markers.row C (coords M).length r.val with
  | data i => exact (ref _).fits fit dest H up π _ space header one
  | _ => exact Nat.two_pow_pos _

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryCounts
section
/-! # Computing the two dynamic list counts and the live sparse geometry words

Each site has a fixed number of boxes and a fixed sparse row schema. Two batched
histograms sum these lengths by the actual cell labels. Every word of the live
source table is then a constant, an existing geometry result, or one of those
two list counts. No dynamic cell table is installed as advice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ E : Type*} [Fintype σ] [Fintype E] {s C k w N M : ℕ}

/-- A tag is either a moving original site or a hardwired cell. -/
abbrev Owner (s C : ℕ) := Fin s ⊕ Fin C

/-- The numeric sources in the sparse public tape. -/
inductive Atom (E : Type*) (C : ℕ)
  | field (field : E)
  | literal (n : ℕ)
  | boxes (c : Fin C)
  | rows (c : Fin C)

/-- Original site-location pins, upstream evaluated scalar words, and validation. -/
abbrev Input (s k w : ℕ) (E : Type*) := (Fin s × Fin k) ⊕ ((E × Fin w) ⊕ Unit)

private noncomputable def scalar {T : Type*} (w n : ℕ) : Fin w → Expr T := PackedHistogram.fixed (Fin.ofNat (2^w) n)

private theorem scalar_value {T : Type*} (x : T → Bool) (w n : ℕ) (h : n < 2^w) :
    wordValue x (scalar w n) = n := by simp [scalar,PackedHistogram.fixed_value,Nat.mod_eq_of_lt h]

/-- Number of designated entries in all sites owned by this cell. -/
def total (owner : Fin s → Fin C) (n : Fin s → ℕ) (c : Fin C) :=
  ∑ j, if owner j = c then n j else 0

private noncomputable def counts (s C k w : ℕ) (E : Type*) [Fintype E] (n : Fin s → ℕ) :
    Frame (Input s k w E) (Fin C × Fin w) :=
  PackedHistogram.queries (layout (Fin s) (Fin C)) (fun j i => .input (.inl (j,i)))
    (fun j => scalar w (n j)) (fun c => scalar k c.val)

private theorem counts_value (n : Fin s → ℕ) (x : Input s k w E → Bool) (owner : Fin s → Fin C)
    (keys : ∀ j, value (fun i => x (.inl (j,i))) = (owner j).val)
    (small : C < 2^k) (fits : ∀ c, total owner n c < 2^w) (c : Fin C) :
    value (fun i => (counts s C k w E n).eval x (c,i)) = total owner n c := by
  have entry (j : Fin s) : n j < 2^w := by
    have h := Finset.single_le_sum (f := fun a : Fin s => if owner a = owner j then n a else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact (by simpa only [total,ite_true] using h : n j ≤ total owner n (owner j)).trans_lt (fits _)
  let K := fun (j : Fin s) i => (StatementCircuit.Expr.input (.inl (j,i)) : Expr (Input s k w E))
  have hk (j) : wordValue x (K j) = (owner j).val := keys j
  have all (a : ℕ) : (∑ j : Fin s, if wordValue x (K j) = a then wordValue x (scalar w (n j)) else 0) < 2^w := by
    simp only [hk,scalar_value x w _ (entry _)]
    by_cases h : a < C
    · have eqn (j : Fin s) : (owner j).val = a ↔ owner j = ⟨a,h⟩ := ⟨fun he => Fin.ext he,fun he => congrArg Fin.val he⟩
      simpa only [eqn,total] using fits ⟨a,h⟩
    · have no (j : Fin s) : (owner j).val ≠ a := by have := (owner j).isLt; omega
      simp [no]
  have read := queries_value (layout (Fin s) (Fin C)) K (fun j => scalar w (n j)) (fun c => scalar k c.val) x all c
  simpa only [counts,K,hk,scalar_value x w _ (entry _),scalar_value x k c.val (c.isLt.trans small),
    Fin.val_inj,total] using read

private abbrev Stage (s C k w : ℕ) (E : Type*) :=
  Input s k w E ⊕ ((Fin C × Fin w) ⊕ (Fin C × Fin w))

private noncomputable def ownerBit (z : Owner s C) (j : Fin k) : Expr (Stage s C k w E) :=
  z.elim (fun v => .input (.inl (.inl (v,j)))) (fun c => scalar k c.val j)

private noncomputable def atomBit (z : Atom E C) (j : Fin w) : Expr (Stage s C k w E) :=
  match z with
  | .field e => .input (.inl (.inr (.inl (e,j))))
  | .literal n => scalar w n j
  | .boxes c => .input (.inr (.inl (c,j)))
  | .rows c => .input (.inr (.inr (c,j)))

private noncomputable def prepare (boxes rows : Fin s → ℕ) (C k w : ℕ) (E : Type*) [Fintype E] :=
  (Crossing.parallelFrame (counts _ C k w E boxes) (counts _ C k w E rows)).withInput

private noncomputable def emit (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) :
    Schema.Pins N M k w E → Expr (Stage s C k w E)
  | .inl (i,.inl j) => ownerBit (data i).1 j
  | .inl (i,.inr j) => atomBit (data i).2 j
  | .inr (.inl (i,j)) => ownerBit (chunk i) j
  | .inr (.inr x) => .input (.inl (.inr x))

/-- Form all public natural words and all chunk cell keys from the true geometry
labels, upstream scalar operands, and the two counts computed by batched sort. -/
noncomputable def frame (up : Frame σ (Input s k w E)) (boxes rows : Fin s → ℕ)
    (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) : Frame σ (Schema.Pins N M k w E) :=
  ((prepare boxes rows C k w E).step (emit data chunk)).subst up

/-- Numerical value of one of the four word sources. -/
def Atom.eval (owner : Fin s → Fin C) (boxes rows : Fin s → ℕ) (field : E → ℕ) : Atom E C → ℕ
  | .field e => field e
  | .literal n => n
  | .boxes c => total owner boxes c
  | .rows c => total owner rows c

/-- Each retained word and the source/descriptor owners are values of the actual
shared frames, with only word-capacity and physical location hypotheses. -/
theorem frame_values (up : Frame σ (Input s k w E)) (boxes rows : Fin s → ℕ)
    (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) (x : σ → Bool)
    (owner : Fin s → Fin C) (keys : ∀ i, value (fun j => up.eval x (.inl (i,j))) = (owner i).val)
    (small : C < 2^k) (bf : ∀ c, total owner boxes c < 2^w) (rf : ∀ c, total owner rows c < 2^w)
    (literals : ∀ i n, (data i).2 = .literal n → n < 2^w) :
    let f := frame up boxes rows data chunk
    let args := fun e => value fun j => up.eval x (.inr (.inl (e,j)))
    (∀ i, value (fun j => f.eval x (.inl (i,.inl j))) = ((data i).1.elim owner id).val) ∧
    (∀ i, value (fun j => f.eval x (.inl (i,.inr j))) = (data i).2.eval owner boxes rows args) ∧
    (∀ i, value (fun j => f.eval x (.inr (.inl (i,j)))) = ((chunk i).elim owner id).val) ∧
    ∀ y, f.eval x (.inr (.inr y)) = up.eval x (.inr y) := by
  intro f args
  let z := (prepare boxes rows C k w E).eval (up.eval x)
  have own (a : Owner s C) : wordValue z (ownerBit a) = (a.elim owner id).val := by
    cases a with
    | inl i => simpa [ownerBit,wordValue,z,prepare,StatementCircuit.Expr.eval] using keys i
    | inr c => exact scalar_value z k c.val (c.isLt.trans small)
  have vals (i) : wordValue z (atomBit (data i).2) = (data i).2.eval owner boxes rows args := by
    cases h : (data i).2 with
    | literal n => exact scalar_value z w n (literals i n h)
    | field e => simp [atomBit,wordValue,z,prepare,StatementCircuit.Expr.eval,Atom.eval,args]
    | boxes c => simpa [atomBit,wordValue,z,prepare,StatementCircuit.Expr.eval,Atom.eval] using
        counts_value boxes (up.eval x) owner keys small bf c
    | rows c => simpa [atomBit,wordValue,z,prepare,StatementCircuit.Expr.eval,Atom.eval] using
        counts_value rows (up.eval x) owner keys small rf c
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun y => ?_⟩
  · exact (by simpa only [f,frame,Frame.subst_eval,Frame.step_eval,emit,wordValue,z] using own (data i).1)
  · exact (by simpa only [f,frame,Frame.subst_eval,Frame.step_eval,emit,wordValue,z] using vals i)
  · exact (by simpa only [f,frame,Frame.subst_eval,Frame.step_eval,emit,wordValue,z] using own (chunk i))
  · simp [f,frame,emit,prepare,StatementCircuit.Expr.eval]

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryArrays
section
/-! # Canonical public and descriptor subsequences of a physical sort return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort Packing.Word RoutingISA.CellPacket

variable {C N p d k w M : ℕ} {E S Orig : Type}

private theorem get_filter {α β : Type*} (xs : List α) (keep : α → Bool) (v : α → β) :
    (((List.finRange xs.length).filter (fun i => keep xs[i.val])).map (fun i => v xs[i.val])) =
      (xs.filter keep).map v := by
  have h := congrArg (fun ys : List α => (ys.filter keep).map v) (List.map_get_finRange xs)
  simpa only [List.filter_map,List.map_map,Function.comp_def,List.get_eq_getElem] using h

private theorem select_eq (rows : List (Fin C × ℕ)) (c : Fin C) :
    (rows.filter (fun r => decide (r.1=c))).map Prod.snd = SiteWords.select c rows := by
  induction rows with
  | nil => rfl
  | cons r rows ih => by_cases h : r.1=c <;> simp [SiteWords.select,h] at ih ⊢ <;> exact ih

/-- The sorted word section of the typed public shape is precisely the public
portion of the private macro packet for this cell. -/
theorem publicArray (D : SiteWords.Directory S Orig C) (fit : C+D.words.length+C ≤ 2^p) (c : Fin C) :
    let owner := fun i : Fin D.words.length => D.words[i.val].1
    let payload := fun i : Fin D.words.length => D.words[i.val].2
    (inside (fun i => Markers.key owner (Markers.row C D.words.length i.val))
      (Markers.start fit c) (Markers.stop fit c)).map
      (fun i => Markers.word payload (Markers.row C D.words.length i.val)) =
    (CellSparse.Packet.Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).flatMap
      CellSparse.Packet.Source.Part.publicBuffer := by
  intro owner payload
  rw [Markers.inside_words]
  exact (get_filter D.words _ Prod.snd).trans ((select_eq D.words c).trans (D.select_words c))

/-- The weighted source-array prefix computed from raw ordinals is exactly the
rank used by a typed span in the public shape. -/
theorem select_prefix (xs : List (Fin C × ℕ)) (c : Fin C) (i : Fin xs.length) :
    (((List.finRange xs.length).take i.val).filter (fun j => decide (xs[j.val].1=c))).length =
      (SiteWords.select c (xs.take i.val)).length := by
  rw [← select_eq,List.length_map]
  have eqn := congrArg (fun ys : List (Fin C × ℕ) => ((ys.take i.val).filter (fun r => decide (r.1=c))).length)
    (List.map_get_finRange xs)
  simpa only [← List.map_take,List.filter_map,List.length_map,Function.comp_def,List.get_eq_getElem] using eqn

/-- First and last public ordinals of the typed block certify the arithmetic
descriptor against the actual stable sort. -/
theorem Links.of_span {raw : List (Fin C × ℕ)} {c : Fin C} {prior : ℕ} {xs : List ℕ}
    (sp : SiteWords.Span raw c prior xs.length) (nonempty : 0 < xs.length)
    {arg : E → ℕ} {slot : Orig → ℕ} {parts : List (CellSparse.Packet.Source.Part Orig)}
    {refs : List (Reference raw.length E)}
    (rest : Links (fun i => raw[i.val].1) c arg slot (prior+xs.length) parts refs) :
    Links (fun i => raw[i.val].1) c arg slot prior (.publicWords xs :: parts)
      (.words sp.first.ordinal sp.last.ordinal :: refs) :=
  .words _ _ nonempty sp.first.owner sp.last.owner
    ((select_prefix raw c sp.first.ordinal).trans sp.first.rank)
    ((select_prefix raw c sp.last.ordinal).trans sp.last.rank) rest

private theorem coord_values (own : Fin M → Fin C) (ref : Fin M → Reference N E)
    (fit : C+N+C ≤ 2^p) (dest H : ℕ) (oper : E ⊕ Fin (2^p) → ℕ) (c : Fin C) :
    ((Schema.coords M).filter (fun r => decide (own r.1 = c))).map
      (fun r => ((ref r.1).fields fit dest H r.2).eval oper) =
    ((List.finRange M).filter (fun i => decide (own i = c))).flatMap
      (fun i => (ref i).values fit dest H oper) := by
  unfold Schema.coords
  generalize List.finRange M = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases eqn : own a = c <;>
      simp [eqn,Reference.values,List.ofFn_succ,ih]


/-- Stable selection in the descriptor bank yields the three evaluated fields of every
selected chunk, including all explicitly reserved blank rows. -/
theorem descriptorSection (fit : C+N+C ≤ 2^p)
    (space : C+(Schema.coords M).length+C ≤ 2^d) (dest H : ℕ)
    (own : Fin M → Fin C) (ref : Fin M → Reference N E) (c : Fin C) (op : E ⊕ Fin (2^p) → ℕ) :
    let down := fun q : Fin (Schema.coords M).length => own ((Schema.coords M)[q.val]).1
    let key := fun i : Fin (2^d) => Markers.key down (Markers.row C (Schema.coords M).length i.val)
    let value := fun i : Fin (2^d) => (Schema.expression C d fit dest H ref i).eval op
    (inside key (Markers.start space c) (Markers.stop space c)).map value =
      (((List.finRange M).filter fun i => decide (own i=c)).map ref).flatMap (Reference.values fit dest H op) := by
  intro down key value
  let data := fun q : Fin (Schema.coords M).length =>
    let z := (Schema.coords M)[q.val]
    ((ref z.1).fields fit dest H z.2).eval op
  have hv (i) : value i = Markers.word data (Markers.row C (Schema.coords M).length i.val) := by
    dsimp only [value,Schema.expression]
    cases Markers.row C (Schema.coords M).length i.val <;> rfl
  rw [funext hv]
  rw [show key = fun i : Fin (2^d) => Markers.key down (Markers.row C (Schema.coords M).length i.val) from rfl,
    Markers.inside_words]
  have lists := get_filter (Schema.coords M) (fun z => decide (own z.1=c))
    (fun z => ((ref z.1).fields fit dest H z.2).eval op)
  rw [lists,coord_values]
  rw [List.flatMap_map]

/-- The descriptor section has no unused triples. It is the native table for
the correctly linked original and public parts, in their canonical order. -/
theorem descriptorArray {Site : Type} (fit : C+N+C ≤ 2^p)
    (space : C+(Schema.coords M).length+C ≤ 2^d) (dest H : ℕ)
    (own : Fin M → Fin C) (owner : Fin N → Fin C) (ref : Fin M → Reference N E)
    (arg : E → ℕ) (slot : Site → ℕ) (fs : Site → List CellSparse.Factor)
    (c : Fin C) (parts : List (CellSparse.Packet.Source.Part Site))
    (linked : Links owner c arg slot 0 parts (((List.finRange M).filter fun i => decide (own i=c)).map ref))
    (π : Equiv.Perm (Fin (2^p)))
    (rank : Monotone fun i => 2*Markers.key owner (Markers.row C N (π i).val)*2^p+(π i).val) :
    let down := fun q : Fin (Schema.coords M).length => own ((Schema.coords M)[q.val]).1
    let key := fun i : Fin (2^d) => Markers.key down (Markers.row C (Schema.coords M).length i.val)
    let value := fun i : Fin (2^d) => (Schema.expression C d fit dest H ref i).eval (Sum.elim arg (fun j => (π.symm j).val))
    (inside key (Markers.start space c) (Markers.stop space c)).map value =
      descriptors (CellSparse.Packet.Source.chunks slot H fs (dest+(π.symm (Markers.start fit c)).val+1) parts) := by
  exact (descriptorSection fit space dest H own ref c _).trans (by
    simpa only [Nat.add_zero] using linked.descriptors fit dest H fs π rank)

end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end
