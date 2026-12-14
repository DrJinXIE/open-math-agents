-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0355x0

-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryBoundaries
section
/-! # The exclusive end address and static report width of each sparse cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open CellSparse CellSparse.Packet
open private selected_eq from OAI.Fused.B0355x0

variable {C p d H dest : ℕ} {S Orig E : Type} {D : SiteWords.Directory S Orig C}
variable {pin : Orig → E} {arg : E → ℕ} {mem : ℕ → ℕ}
variable {fit : C+D.words.length+C ≤ 2^p} {space : C+(coords (D.referenceRows pin).length).length+C ≤ 2^d}
variable {π : Equiv.Perm (Fin (2^p))}

/-- The actual stop marker is strictly after the start, and it is the exclusive
end of the native three-word descriptor interval, even for a cell with no sites. -/
theorem Buffers.descriptor_end
    (h : Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π) (c : Fin C) :
    let bank := descriptorBank dest p
    let lo := Markers.start space c
    let hi := Markers.stop space c
    let r := sectionRange mem bank lo hi
    mem (bank+(2^d+lo.val)) < mem (bank+(2^d+hi.val)) ∧
      r.1+r.2 = bank+mem (bank+(2^d+hi.val)) := by
  intro bank lo hi r
  have len := (h.chunks c).1
  rw [selected_eq] at len
  change mem (bank+(2^d+hi.val))-mem (bank+(2^d+lo.val))-1 = _ at len
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  change _ ∧ bank+mem (bank+(2^d+lo.val))+1+(mem (bank+(2^d+hi.val))-mem (bank+(2^d+lo.val))-1) = _
  omega

end CellPacketGeometry.Schema

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet

variable {E I Orig : Type} {s C : ℕ}

/-- The numeric report addresses come from the branch. The local prepass reads
their width from a public length-only table generated from the template. -/
def Template.reportWordCount (T : Template E I Orig s C) (c : Fin C) : ℕ :=
  1+((T.reports c).map fun row => 1+row.length).sum

/-- The length-only control gives the exact word count of the real report section. -/
theorem Template.reportWordCount_eq (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) (c : Fin C) :
    T.reportWordCount c = (fieldList vector ((T.directory owner args fields).reports c)).length := by
  simp [Template.reportWordCount,Template.directory,fieldList,vector,List.length_flatMap,List.map_map,
    Function.comp_def,Nat.add_comm]

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryFixed
section
/-! # Executing a fixed geometry gate table against the branch's sparse directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E S Orig : Type} [Fintype σ] [Fintype E] {C N M p d k w u : ℕ}

/-- A fixed gate table can be validated directly against the typed directory on
each input. Only the static reference operands must agree between branches.
Owner labels and numeric operands are evaluated by the shared source circuit. -/
theorem execute_fixed (fit : C+N+C ≤ 2^p) (space : C+(coords M).length+C ≤ 2^d)
    (H : ℕ) (refs : Fin M → Reference N E) (up : Frame σ (Pins N M k w E))
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w)
    (f : BroadcastFrame) (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (frameFits : f.Fits w (pub 0).val) (stripeFits : a.Fits f w (pub 0).val)
    (keysFit : C < 2^k) (sourceFit : l.dest+2^p < 2^w) (hd : 2^d ≤ 2^w)
    (header : H < 2^w) (one : 1 < 2^w)
    (D : SiteWords.Directory S Orig C) (pin : Orig → E)
    (nEq : N = D.words.length) (mEq : M = (D.referenceRows pin).length)
    (same : ∀ i, (cast (congrArg (fun n => Reference n E) nEq) (refs i)) =
      ((D.referenceRows pin).get (i.cast mEq)).2) :
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let t := compile (joint (source C p d up) (expression C d fit l.dest H refs)) pins
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    up.eval input (.inr (.inr (.inr ()))) = true →
    (∀ i : Fin N, (D.words[i.val]?).map (fun z => (z.1.val,z.2)) =
      some (value (fun j => up.eval input (.inl (i,.inl j))),value (fun j => up.eval input (.inl (i,.inr j))))) →
    (∀ i : Fin M, value (fun j => up.eval input (.inr (.inl (i,j)))) =
      ((D.referenceRows pin).get (i.cast mEq)).1.val) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)),
      Runs pub mac reconstruct s m es z mz ∧ traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Buffers D (nEq ▸ fit) (mEq ▸ space) l.dest H (fun i => ((D.referenceRows pin).get i).2)
        (fun i => ((D.referenceRows pin).get i).1)
        (fun e => value fun j => up.eval input (.inr (.inr (.inl (e,j))))) (readings mz) π ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  subst N
  subst M
  have refs_eq : refs = fun i => ((D.referenceRows pin).get i).2 := funext same
  subst refs
  intro input t layout physical valid words owners
  have both i := words i
  simp only [List.getElem?_eq_getElem (Fin.isLt _),Option.map_some,Option.some.injEq,Prod.mk.injEq] at both
  exact execute_buffers D fit space H _ _ up pub mac s m f a L P l base start src pins x frameFits
    stripeFits keysFit sourceFit hd header one layout physical valid (fun i => (both i).1.symm)
    (fun i => (both i).2.symm) owners

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySpanShape
section
/-! # Static geometry ordinal formulas

The actual absolute indices used as the public descriptor operands depend only on
the lengths of the local public encodings in their original order. A change of cell
labels or of scalar payloads at fixed lengths leaves these indices fixed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Box boxPart)

variable {C : ℕ} {S Orig : Type}

/-- Length of a source block in raw order ignores all current cell labels. -/
theorem siteRows_length (owner : S → Fin C) (emit : S → List ℕ) (sites : List S) :
    (siteRows owner emit sites).length = (sites.map fun s => (emit s).length).sum := by
  simp [siteRows,List.length_flatMap,tag]

private theorem constant_length (owner : S → Fin C) (emit : S → List ℕ) (sites : List S) (n : ℕ)
    (shape : ∀ s, (emit s).length = n) : (siteRows owner emit sites).length = sites.length*n := by
  rw [siteRows_length]
  simp only [shape]
  rw [show (fun _ : S => n) = Function.const S n from rfl,List.map_const,List.sum_replicate_nat]

private theorem pos_cast {raw : List (Fin C × ℕ)} {c : Fin C} {a b : ℕ} (ab : a=b)
    (x : Position raw c a) (t : Position raw c a = Position raw c b) :
    (t.mp x).ordinal = x.ordinal := by subst b; rfl

private theorem pos_rec {raw : List (Fin C × ℕ)} {c : Fin C} {a b : ℕ} (h : a=b)
    (x : Position raw c a) : (h ▸ x : Position raw c b).ordinal = x.ordinal := by subst b; rfl

private theorem span_rec {raw : List (Fin C × ℕ)} {c : Fin C} {a b n : ℕ} (h : a=b)
    (x : Span raw c a n) :
    (h ▸ x : Span raw c b n).first.ordinal = x.first.ordinal ∧
    (h ▸ x : Span raw c b n).last.ordinal = x.last.ordinal := by subst b; exact ⟨rfl,rfl⟩

private theorem position_val {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post) (i : Fin xs.length) :
    (position c pre xs post split i).ordinal.val = pre.length+i.val := by subst raw; rfl

private theorem span_first {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post) (ne : 0<xs.length) :
    (span c pre xs post split ne).first.ordinal.val = pre.length := by
  exact position_val c pre xs post split ⟨0,ne⟩

private theorem span_last {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post) (ne : 0<xs.length) :
    (span c pre xs post split ne).last.ordinal.val = pre.length+(xs.length-1) := by
  unfold span
  simp only
  rw [pos_cast (by dsimp only; omega)]
  exact position_val c pre xs post split ⟨xs.length-1,by omega⟩

/-- Each cell header occupies exactly two raw words at its hardwired cell offset. -/
theorem Directory.header_ordinals (D : Directory S Orig C) (c : Fin C) :
    (D.headerSpan c).first.ordinal.val = c.val*2 ∧ (D.headerSpan c).last.ordinal.val = c.val*2+1 := by
  unfold Directory.headerSpan
  simp only
  rw [(span_rec _ _).1,(span_rec _ _).2,span_first,span_last]
  rw [constant_length _ _ _ 2 (fun _ => rfl)]
  simp

/-- Sum of public word lengths of all preceding sites and the preceding boxes at
this site. It counts the global source columns after the two-word cell headers. -/
def Directory.boxOffset (D : Directory S Orig C) (i : Fin D.sites.length)
    (j : Fin (D.boxes D.sites[i.val]).length) :=
  C*2 + ((D.sites.take i.val).map fun s => (boxWords (D.boxes s)).length).sum +
    (boxWords ((D.boxes D.sites[i.val]).take j.val)).length

private theorem headers_length (D : Directory S Orig C) : D.headers.length = C*2 := by
  unfold Directory.headers cellRows
  rw [constant_length _ _ _ 2 (fun _ => rfl),List.length_finRange]

private theorem counts_length (D : Directory S Orig C) : D.counts.length = C := by
  unfold Directory.counts cellRows
  rw [constant_length _ _ _ 1 (fun _ => rfl),List.length_finRange,Nat.mul_one]

/-- A known box always occupies its static public range regardless of its cell. -/
theorem Directory.box_ordinals (D : Directory S Orig C) (i : Fin D.sites.length)
    (j : Fin (D.boxes D.sites[i.val]).length) (fs : List Factor)
    (known : (D.boxes D.sites[i.val])[j.val] = Sum.inl fs) :
    (D.boxSpan i j fs known).first.ordinal.val = D.boxOffset i j ∧
    (D.boxSpan i j fs known).last.ordinal.val = D.boxOffset i j + ((fieldList factor fs).length-1) := by
  unfold Directory.boxSpan
  simp only [span_first,span_last,List.length_append,siteRows_length,headers_length,tag,List.length_map,
    Directory.boxOffset,true_and]

/-- Index of the record-list count in the global unsorted public word stream. -/
def Directory.countOffset (D : Directory S Orig C) (c : Fin C) :=
  C*2 + (D.sites.map fun s => (boxWords (D.boxes s)).length).sum + c.val

/-- First raw word of the report for the specified cell. -/
def Directory.reportOffset (D : Directory S Orig C) (c : Fin C) :=
  C*2 + (D.sites.map fun s => (boxWords (D.boxes s)).length).sum + C +
    (D.sites.map fun s => ((D.rows s).flatMap record).length).sum +
    (((List.finRange C).take c.val).map fun a => (fieldList vector (D.reports a)).length).sum

/-- The final reference joins raw ordinals in the static count and report sections. -/
theorem Directory.tail_ordinals (D : Directory S Orig C) (c : Fin C) :
    (D.tailSpan c).first.ordinal.val = D.countOffset c ∧
    (D.tailSpan c).last.ordinal.val = D.reportOffset c + ((fieldList vector (D.reports c)).length-1) := by
  unfold Directory.tailSpan
  simp only
  rw [pos_rec,pos_rec,span_first,span_last]
  simp only [List.length_append]
  rw [constant_length id (fun a => [(D.cellRecords a).length]) _ 1 (fun _ => rfl)]
  simp [Directory.countOffset,Directory.reportOffset,headers_length,counts_length,Directory.boxRows,
    Directory.recordRows,siteRows_length]

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryBufferedOutput
section
/-! # Reading the sparse cell buffers out of the joint Boolean geometry output

A larger native emitter may publish the cell-packet output as one of its banks.
The two sorting permutations and every section address then follow directly from
the words actually written by that emitter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding RoutingISA.CellPacket
open private values_length from OAI.Fused.B0355x0

variable {σ E S Orig : Type} [Fintype σ] [Fintype E] {C p d k w M N : ℕ}

/-- Decode the two sorted banks in RAM solely from the word-by-word output of
the true joint geometry frame. The header and descriptor positions are taken
from their inverse-permutation banks. -/
theorem buffers_of_output (D : SiteWords.Directory S Orig C) (fit : C+D.words.length+C ≤ 2^p)
    (space : C+(coords M).length+C ≤ 2^d) (dest H : ℕ) (refs : Fin M → Reference D.words.length E)
    (own : Fin M → Fin C) (upstream : Frame σ (Pins D.words.length M k w E)) (input : σ → Bool)
    (keysFit : C < 2^k) (sourceFit : dest+2^p < 2^w) (hd : 2^d ≤ 2^w) (header : H<2^w) (one : 1<2^w)
    (pw : ∀ i : Fin D.words.length, value (fun j => upstream.eval input (.inl (i,.inl j))) = D.words[i.val].1.val)
    (words : ∀ i : Fin D.words.length, value (fun j => upstream.eval input (.inl (i,.inr j))) = D.words[i.val].2)
    (pr : ∀ i : Fin M, value (fun j => upstream.eval input (.inr (.inl (i,j)))) = (own i).val)
    (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total p d), mem (dest+i.val) =
      value (fun j => (joint (source C p d upstream) (expression C d fit dest H refs)).eval input (.inl (i,j)))) :
    ∃ π : Equiv.Perm (Fin (2^p)), Buffers D fit space dest H refs own
      (fun e => value fun j => upstream.eval input (.inr (.inr (.inl (e,j))))) mem π := by
  let sourceFrame := source C p d upstream
  let expr := expression C d fit dest H refs
  let up := sourceFrame.eval input
  let raw := fun i => up (.inl i)
  let owner := fun i : Fin D.words.length => D.words[i.val].1
  let down := fun i : Fin (coords M).length => own ((coords M)[i.val]).1
  let arg := fun e => value fun j => upstream.eval input (.inr (.inr (.inl (e,j))))
  obtain ⟨pk,pv,dk,rest⟩ := source_values (p := p) (d := d) upstream input owner own keysFit pw pr
  have hp : 2^p ≤ 2^w := by omega
  obtain ⟨π,rank,wp,rp,second⟩ := joint_values sourceFrame expr input hp hd
  obtain ⟨τ,order,wd,rt⟩ := second (fun i => expression_fits fit dest H refs up π i sourceFit header one)
  let K := fun i : Fin (2^d) => value fun j => up (.inr (.inl (i,j)))
  have pkey : Stable.key raw = fun i => Markers.key owner (Markers.row C D.words.length i.val) := funext pk
  have pword : Stable.weight raw = fun i => Markers.word (fun j : Fin D.words.length => D.words[j.val].2)
      (Markers.row C D.words.length i.val) := funext fun i => (pv i).trans
        (congrArg (fun g => Markers.word g (Markers.row C D.words.length i.val)) (funext words))
  have dkey : K = fun i => Markers.key down (Markers.row C (coords M).length i.val) := funext dk
  have op : operands up π = Sum.elim arg (fun j => (π.symm j).val) := by
    funext e
    cases e with
    | inl v => exact congrArg value (funext fun j => rest (.inl (v,j)))
    | inr j => rfl
  have pos (i : Fin (2^p)) : mem (dest+(2^p+i.val)) = (π.symm i).val :=
    (output (outputIndex (.inl (.inr i)))).trans (rp i)
  change Monotone (fun i => 2*Stable.key raw (π i)*2^p+(π i).val) at rank
  refine ⟨π,⟨by simpa only [pkey] using rank,pos,?_,?_⟩⟩
  · intro c
    have same : Stable.key raw (Markers.start fit c) = Stable.key raw (Markers.stop fit c) := by rw [pkey]; simp [Markers.key]
    obtain ⟨size,stored⟩ := range_read (Stable.key raw) (Stable.weight raw) mem dest π rank
      (fun i => (output (outputIndex (.inl (.inl i)))).trans (wp i)) pos _ _ same
    rw [pkey,pword,publicArray] at stored
    rw [pkey] at size
    have len := congrArg List.length (publicArray D fit c)
    simp only [List.length_map] at len
    exact ⟨size.trans len,stored⟩
  · intro c
    have vals (i : Fin (2^d)) : mem (descriptorBank dest p+i.val) = (expr (τ i)).eval (operands up π) := by
      simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,Sum.map_inl,
        finSumFinEquiv_apply_right,finSumFinEquiv_apply_left,Fin.val_natAdd,Fin.val_castAdd] using
        (output (outputIndex (.inr (.inl i)))).trans (wd i)
    have positions (i : Fin (2^d)) : mem (descriptorBank dest p+(2^d+i.val)) = (τ.symm i).val := by
      simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,Fin.val_natAdd] using
        (output (outputIndex (.inr (.inr i)))).trans (rt i)
    have same : K (Markers.start space c) = K (Markers.stop space c) := by rw [dkey]; simp [Markers.key]
    obtain ⟨size,stored⟩ := range_read K (fun i => (expr i).eval (operands up π)) mem (descriptorBank dest p)
      τ order vals positions _ _ same
    rw [dkey,op] at stored
    have selected := descriptorSection fit space dest H own refs c (Sum.elim arg (fun j => (π.symm j).val))
    rw [selected] at stored
    rw [dkey] at size
    have len := congrArg List.length selected
    simp only [List.length_map,values_length] at len
    exact ⟨by simpa only [List.length_map] using size.trans len,stored⟩

/-- Instantiate a fixed geometry frame on the branch whose source ordinals and
true descriptor operands it represents. The RAM evidence is only the frame's
public output words in their canonical bank order. -/
theorem fixed_buffers_of_output (fit : C+N+C ≤ 2^p) (space : C+(coords M).length+C ≤ 2^d)
    (dest H : ℕ) (refs : Fin M → Reference N E) (up : Frame σ (Pins N M k w E)) (x : σ → Bool)
    (keysFit : C<2^k) (sourceFit : dest+2^p<2^w) (hd : 2^d≤2^w) (header : H<2^w) (one : 1<2^w)
    (D : SiteWords.Directory S Orig C) (pin : Orig → E)
    (nEq : N = D.words.length) (mEq : M = (D.referenceRows pin).length)
    (same : ∀ i, cast (congrArg (fun n => Reference n E) nEq) (refs i) = ((D.referenceRows pin).get (i.cast mEq)).2)
    (words : ∀ i : Fin N, (D.words[i.val]?).map (fun z => (z.1.val,z.2)) =
      some (value (fun j => up.eval x (.inl (i,.inl j))),value (fun j => up.eval x (.inl (i,.inr j)))))
    (owners : ∀ i, value (fun j => up.eval x (.inr (.inl (i,j)))) = ((D.referenceRows pin).get (i.cast mEq)).1.val)
    (mem : ℕ → ℕ) (output : ∀ i : Fin (Total p d), mem (dest+i.val) =
      value (fun j => (joint (source C p d up) (expression C d fit dest H refs)).eval x (.inl (i,j)))) :
    ∃ π : Equiv.Perm (Fin (2^p)), Buffers D (nEq ▸ fit) (mEq ▸ space) dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) (fun e => value fun j => up.eval x (.inr (.inr (.inl (e,j))))) mem π := by
  subst N
  subst M
  have href : refs = fun i => ((D.referenceRows pin).get i).2 := funext same
  subst refs
  have both i := words i
  simp only [List.getElem?_eq_getElem (Fin.isLt _),Option.map_some,Option.some.injEq,Prod.mk.injEq] at both
  exact buffers_of_output D fit space dest H _ _ up x keysFit sourceFit hd header one
    (fun i => (both i).1.symm) (fun i => (both i).2.symm) owners mem output

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryTotals
section
/-! # Charging disjoint real cell packet sections to their global source arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
variable {C : ℕ} {S Orig : Type} {A : Type*}

/-- Every word of the true geometry source has a unique cell label. -/
theorem select_sum (rows : List (Fin C × ℕ)) : ∑ c : Fin C, (select c rows).length = rows.length := by
  induction rows with
  | nil => simp [select]
  | cons a rows ih =>
    have step (c : Fin C) : (select c (a::rows)).length = (if c=a.1 then 1 else 0) + (select c rows).length := by
      by_cases h : c=a.1 <;> simp [select,h,Eq.comm (a:=a.1),Nat.add_comm]
    simp only [step,Finset.sum_add_distrib,ih,List.length_cons]
    simp [Nat.add_comm]

/-- Sum of the genuine packet public buffers equals the length of the actual
global sparse word array, even when some cells have no owned sites. -/
theorem Directory.public_sum (D : Directory S Orig C) :
    (∑ c : Fin C, ((Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).flatMap
      Source.Part.publicBuffer).length) = D.words.length := by
  simpa only [← D.select_words] using select_sum D.words

/-- Each owned site table contributes its real entries once across all cells.
One may filter for private entries before taking this sum. -/
theorem owned_sum (sites : List S) (owner : S → Fin C) (values : S → List A) :
    (∑ c : Fin C, ((owned c owner sites).flatMap values).length) = (sites.flatMap values).length := by
  induction sites with
  | nil => simp [owned]
  | cons a sites ih =>
    have step (c : Fin C) : ((owned c owner (a::sites)).flatMap values).length =
        (if c=owner a then (values a).length else 0) + ((owned c owner sites).flatMap values).length := by
      by_cases h : c=owner a <;> simp [owned,h,Eq.comm (a:=owner a)]
    simp only [step,Finset.sum_add_distrib,ih,List.flatMap_cons,List.length_append]
    simp

/-- All merged one-copy box counts sum to the number of actual static boxes. -/
theorem Directory.box_sum (D : Directory S Orig C) :
    (∑ c : Fin C, (D.cellBoxes c).length) = (D.sites.flatMap D.boxes).length :=
  owned_sum ..

/-- Sum of just the opaque source boxes, for the one-copy original transmission charge. -/
theorem Directory.private_sum (D : Directory S Orig C) :
    (∑ c : Fin C, ((D.cellBoxes c).filterMap Sum.getRight?).length) =
      (D.sites.flatMap fun s => (D.boxes s).filterMap Sum.getRight?).length := by
  simpa only [Directory.cellBoxes,List.filterMap_flatMap] using
    owned_sum D.sites D.owner (fun s => (D.boxes s).filterMap Sum.getRight?)

end CellPacketGeometry.SiteWords

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet
variable {s C p d : ℕ} {E I Orig : Type}

/-- The sum of the true per-cell public word counts is bounded by the actual first
sort capacity; restricting to any one team's cells only reduces the sum. -/
theorem Template.public_sum_le (T : Template E I Orig s C) (owner : Fin s → Fin C) (args : E → ℕ)
    (fields : Fin s → I → ℕ) (fit : C+T.atoms.length+C ≤ 2^p) (cells : Finset (Fin C)) :
    let D := T.directory owner args fields
    (∑ c ∈ cells, ((Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).flatMap
      Source.Part.publicBuffer).length) ≤ 2^p := by
  intro D
  have all := D.public_sum
  have shape : D.words.length = T.atoms.length := by
    simpa only [List.length_map] using (congrArg List.length (T.atoms_eval owner args fields)).symm
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ cells)).trans (all.le.trans (shape.le.trans (by omega)))

/-- The number of emitted header, box, and reserved tail descriptors, before grouping. -/
theorem Template.chunkLabels_length (T : Template E I Orig s C) :
    T.chunkLabels.length = 5*C+((List.finRange s).flatMap T.boxes).length := by
  simp [Template.chunkLabels,List.length_flatMap,Nat.mul_comm]
  omega

/-- The subset of cells owned by one team pays at most the true global directory
size, including the three spare triples for its supplemental record prepass. -/
theorem Template.descriptors_sum_le (T : Template E I Orig s C) (owner : Fin s → Fin C) (args : E → ℕ)
    (fields : Fin s → I → ℕ) (fit : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d)
    (cells : Finset (Fin C)) :
    let D := T.directory owner args fields
    (∑ c ∈ cells, 3*((Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).length+3)) ≤ 2^d := by
  intro D
  have n (c : Fin C) : (Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).length+3 =
      5+(D.cellBoxes c).length := by simp [Source.plan]; omega
  have sum : (∑ c : Fin C, 3*(5+(D.cellBoxes c).length)) = 3*T.chunkLabels.length := by
    rw [← Finset.mul_sum,Finset.sum_add_distrib,D.box_sum,T.chunkLabels_length]
    simp [D,Template.directory,Nat.mul_comm]
  simp only [n]
  apply (Finset.sum_le_sum_of_subset (Finset.subset_univ cells)).trans
  rw [sum]
  have len : (Schema.coords T.chunkLabels.length).length = 3*T.chunkLabels.length := by
    simp [Schema.coords,List.length_flatMap,Nat.mul_comm]
  omega

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end
