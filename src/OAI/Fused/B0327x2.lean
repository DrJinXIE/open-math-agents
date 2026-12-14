-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0327x1
import OAI.Fused.B0263x1
import OAI.Fused.B0279x8
import OAI.Fused.B0316
import OAI.Fused.B0249x1
import OAI.Fused.B0192x0

-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportBundle
section
/-! # Executing the complete native kernel for a delivered bottom bundle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyPacketEmit
open DiagonalTallyBits TallySidecar
open Packing.BottomReports
open private decoded_field from OAI.Fused.B0327x1

/-- Chronological write of the packed metadata, the private checker bindings, and the
actual reference and descriptor tables for all copies of the marked positions. -/
def bundleImage {w : ℕ} (m : Memory w) (f : DiagonalTallyOperandArray.Frame) (g : Writer.Frame)
    (H : ℕ) (ps : List Position) (rel : ℕ → ℕ) : ℕ → ℕ :=
  f.image .unary (Writer.write (readings (outputMemory m g.side (words H ps))) g.dst
    (((g.rows rel ps.length)++[g.zeroRow ps.length]).flatMap CellSparse.Packet.record))

/-- All output cursors of the current bundle, including the private-stack report cursor. -/
structure BundleResult (f : DiagonalTallyOperandArray.Frame) (g : Writer.Frame)
    (n : ℕ) (r : Reg → ℕ) : Prop where
  /-- Persistent decoded metadata immediately after the count and triples. -/
  packed : r 20=f.side+1+3*n
  /-- Compact external use-report pointer after all marked copies. -/
  external : r 22=f.external+f.nrefs .unary
  /-- Corresponding use cursor inside the private macro assignment. -/
  privateUse : r 24=g.useStart+n*g.copies
  /-- Supplemental checker packet cursor, including the zero-padding row. -/
  supplement : r 28=g.dst+9*n+6
  /-- Number of supplemental records, including the padding record. -/
  supplementCount : r 29=g.previousRows+n+1
  /-- Next five-word operand descriptor. -/
  descriptors : r 30=f.descriptors+5*f.nrows .unary
  /-- Next indirect bit-address vector. -/
  refs : r 31=f.refs+f.nrefs .unary
  /-- Accumulated local operand count. -/
  operands : r 32=f.prior+f.nrows .unary

/-- Exact physical execution on a genuine decoded box, with no table of selected rows
in the common advice. The number of copies affects the operand writer and the lane
strides, while the sidecar is read just once per bottom bundle. -/
theorem bundleKernel_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : DiagonalTallyOperandArray.Frame) (g : Writer.Frame)
    (p H : ℕ) (ps : List Position) (rel : ℕ → ℕ)
    (load : f.Loaded (readings s)) (lg : g.loaded (.ofWords s m))
    (fit : f.Fits .unary w) (fg : g.Fits w ps.length rel)
    (marks : f.marked=ps.length) (hp : (s 16).val=p) (hh : (s 17).val=H) (hw : H ≤ w)
    (rawRoom : p+(1+3*ps.length)*H<2^w) (sideRoom : g.side+(1+3*ps.length)<2^w)
    (separate : p+(1+3*ps.length)*H ≤ g.side ∨ g.side+(1+3*ps.length) ≤ p)
    (valid : Fits H ps) (raw : WordsAt m p (words H ps))
    (rows : ∀ i (hi : i<ps.length), rel i=ps[i].stagedReportRel)
    (refSep : f.side<f.refs) (descSep : f.side<f.descriptors) :
    ∃ es t mt, Runs pub mac bundleKernel s m es t mt ∧
      traceCost es ≤ TallySidecar.headerSetup.slots+DiagonalTallyBits.ticks 1 H+rowsSetup.slots+
        DiagonalTallyBits.ticks (3*ps.length) H+(28*ps.length+23)+f.cost .unary+advancePacked.slots ∧
      readings mt=bundleImage m f g H ps rel ∧ BundleResult f g ps.length (readings t) := by
  have side : f.side=g.side := load.side.symm.trans lg.1.2.1
  obtain ⟨a,t₁,m₁,r₁,c₁,h₁⟩ := Writer.decode_write_runs pub mac s m g p H ps rel lg fg hp hh hw
    rawRoom sideRoom separate valid raw rows
  have l₁ : f.Loaded (readings t₁) := by
    obtain ⟨a,b,c,d,e,h,i,j,k,l⟩ := load
    constructor <;> first | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans a
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans b
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans c
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans d
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans e
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans h
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans i
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans j
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans k
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans l
  let before := readings (outputMemory m g.side (words H ps))
  let rows' := ((g.rows rel ps.length)++[g.zeroRow ps.length]).flatMap CellSparse.Packet.record
  have out₁ : readings m₁=Writer.write before g.dst rows' := h₁.image
  have len : rows'.length=9*ps.length+6 := by
    simp [rows',List.flatMap_append,g.rows_words_length,Writer.Frame.zeroRow,CellSparse.Packet.record,CellSparse.Packet.port]
  have hdr₁ : (m₁ f.side).val=f.marked := by
    change readings m₁ f.side=_
    rw [out₁,side,Writer.write_outside _ _ _ _ (by rw [len]; have := fg.disjoint; omega),marks]
    have hd := decoded_field m g.side H ps hw valid 0 (by simp [fields])
    simpa [before,readings,fields] using hd
  obtain ⟨b,t₂,m₂,r₂,c₂,h₂,ext,desc,refs,oper⟩ :=
    DiagonalTallyOperandArray.writer_runs f .unary pub mac t₁ m₁ l₁ fit hdr₁
  have img : readings m₂=bundleImage m f g H ps rel := by rw [h₂,out₁]; rfl
  have hdr₂ : (m₂ f.side).val=f.marked := by
    change readings m₂ f.side=_
    rw [h₂,DiagonalTallyOperandArray.Frame.image,written_before _ _ _ descSep,written_before _ _ _ refSep]
    exact hdr₁
  have ptr : (t₂ 20).val=f.side := (congrArg Fin.val (r₂.keepsReg (by decide))).trans l₁.side
  have hs := fit.sideEnd
  have hm := fit.small
  have hwpos : w≠0 := by rintro rfl; simp at hm
  have safe : advancePacked.safeReadOnly w (readings pub) (readings m₂) (readings t₂) := by
    simp [advancePacked,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      readings,ptr,hdr₂,hwpos]; omega
  obtain ⟨c,t₃,r₃,c₃,e₃⟩ := advancePacked.runReadOnly pub mac m₂ t₂ safe
  have pack : readings t₃ 20=f.side+1+3*ps.length := by
    rw [e₃]
    simp [advancePacked,Code.block,Code.evalNat,Function.update,addressOp,readings,ptr,hdr₂,marks]; omega
  refine ⟨_,_,_,r₁.seq (r₂.seq r₃),?_,img,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost c) ≤ _
    omega
  · have keep (j : Reg) (h : advancePacked.keeps j=true) := congrArg Fin.val (r₃.keepsReg h)
    have keep' (j : Reg) (h : (DiagonalTallyOperandArray.writer .unary).keeps j=true) :=
      congrArg Fin.val (r₂.keepsReg h)
    exact ⟨pack,(keep 22 (by decide)).trans ext,
      (keep 24 (by decide)).trans ((keep' 24 (by decide)).trans h₁.useLane),
      (keep 28 (by decide)).trans ((keep' 28 (by decide)).trans h₁.output),
      (keep 29 (by decide)).trans ((keep' 29 (by decide)).trans h₁.count),
      (keep 30 (by decide)).trans desc,(keep 31 (by decide)).trans refs,(keep 32 (by decide)).trans oper⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorNativeBucket
section
/-! # Feeding the actual stable-bucket output to the native sparse writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM FragmentBucket Diagonal.ExternalSew.Fragments

/-- The chronological stable-bucket subsequence of the three producer passes
is the span list passed to the private restoration proof. -/
theorem span_list {l : FragmentBucket.Layout} (tag : Fin l.rows → Fin l.cells)
    (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool) (c : Fin l.cells) (qs : List Quad)
    (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell) :
    ((List.finRange l.rows).filter (fun i => tag i=c)).map (fun i => (q i).span data) =
      spans qs data c.val := by
  rw [← enumeration,spans,List.ofFn_eq_map,List.filter_map,List.map_map]
  congr 2
  funext i
  change decide (tag i=c)=decide ((q i).cell=c.val)
  rw [← owner]
  by_cases e : tag i=c
  · simp [e]
  · simp [e]; exact fun h => e (Fin.ext h)

/-- The actual physical cell base and count, read from the two-word header
after the native stable scatter, are the start and length of its true spans. -/
theorem cell_header {l : FragmentBucket.Layout} {tag : Fin l.rows → Fin l.cells} {before z : NatState}
    (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool) (c : Fin l.cells) (qs : List Quad)
    (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell)
    (result : Result l tag (fun i => FragmentRows.fieldValue (q i)) before z) :
    z.mem (l.pairs+2*c.val)=start tag c.val ∧
    z.mem (l.pairs+2*c.val+1)=(spans qs data c.val).length := by
  refine ⟨result.starts c,?_⟩
  rw [result.counts,←span_list tag q data c qs enumeration owner,←stable_cell]
  simp

/-- All three fields at every sorted word address are the actual logical
offset, physical source and length. Reading those true inputs gives precisely
the spans of the genuine emitted stream in their original order. -/
theorem rows_from_bucket {w : ℕ} {l : FragmentBucket.Layout} {tag : Fin l.rows → Fin l.cells}
    {before : NatState} {s : Bank w} {m : Memory w} (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool)
    (c : Fin l.cells) (qs : List Quad) (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell)
    (result : Result l tag (fun i => FragmentRows.fieldValue (q i)) before (.ofWords s m))
    : ∀ i : Fin (spans qs data c.val).length,
      Row m (l.triples+3*start tag c.val+3*i.val) (spans qs data c.val)[i] := by
  let P (rs : List Span) := ∀ i : Fin rs.length, Row m (l.triples+3*start tag c.val+3*i.val) rs[i]
  change P (spans qs data c.val)
  rw [←span_list tag q data c qs enumeration owner,←stable_cell]
  let atSlot (k : Fin (count tag c)) := (dest tag).symm (cellPos tag c k)
  intro i
  let k : Fin (count tag c) := ⟨i.val,by simpa using i.isLt⟩
  have field (j : Fin 3) : readings m (l.triples+3*start tag c.val+3*i.val+j.val)=FragmentRows.fieldValue (q (atSlot k)) j := by
      have h := result.fields (atSlot k) j
      change readings m (l.triples+3*(dest tag (atSlot k)).val+j.val)=_ at h
      simpa [atSlot,cellPos_val,k,Nat.mul_add,Nat.add_assoc] using h
  have idx : ((List.finRange (count tag c)).map (fun k => (q (atSlot k)).span data))[i.val]
        =(q (atSlot k)).span data := by simp [k]
  change Row m _ (((List.finRange (count tag c)).map (fun k => (q (atSlot k)).span data))[i.val])
  rw [idx]
  exact ⟨field 0,field 1,(field 2).trans (by simp [FragmentRows.fieldValue,Quad.span,Quad.words])⟩

/-- All three fields at every sorted word address are the actual logical
offset, physical source and length. Reading those true inputs gives precisely
the spans of the genuine emitted stream in their original order. -/
theorem stored_from_bucket {w : ℕ} {l : FragmentBucket.Layout} {tag : Fin l.rows → Fin l.cells}
    {before : NatState} {s : Bank w} {m : Memory w} (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool)
    (c : Fin l.cells) (qs : List Quad) (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell)
    (result : Result l tag (fun i => FragmentRows.fieldValue (q i)) before (.ofWords s m))
    (reads : ∀ r ∈ spans qs data c.val, r.Reads m)
    (tb : ℕ) (tail : List Bool) (report : CompactWrite.Source m tb tail) :
    Stored m (l.triples+3*start tag c.val) tb (spans qs data c.val) tail :=
  ⟨rows_from_bucket q data c qs enumeration owner result,reads,report⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchWiredGrid
section
/-! # Within-team links are private before placement on the public deck grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r t pins link inner n : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t pins link inner n Edge)

omit [Fintype Edge] in
private theorem free_slots_le : r * publicWidth G ≤ r*n :=
  Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth G) inner).trans G.fits)

/-- Uniform public layout for the actual live fields. There are no public
ports for interior handoffs, sorter messages, zero clamps or trailing padding.
The address block width uses the entire r*n-slot envelope of Section 7.3. -/
noncomputable def wiredGrid {D : ℕ} (q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    Network D (Fin r × Fin (publicWidth G)) (fun _ => 1) :=
  publicGridSlots position (step q (depth+2)) finProdFinEquiv order (fun _ => 1) (r*n) (free_slots_le G)
    (batchVolume n r) (q*(1+3*depth^3))

/-- The precise repeated bottom-grid realization, after every within-team
physical variable has become a private verifier input. Only the public
literal/exterior/pin field ordinals are handed to the placement procedure.
The same term family works over every coefficient ring and all field values. -/
theorem tagged_wired_batch_bundle {Gadget : Type} {D g s : ℕ} (q depth copies : ℕ)
    (d : Fin n) (state : Fin g) (hn : n = d.val+1) (hg : g ≤ 2*n+s+1) (hr : (n+s+2)^24 ≤ r)
    (hedge : Fintype.card Edge ≤ r*inner)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    let M := (wiredGrid G q depth order position).repeatGrid copies
    let Param := GrammarLabel (Fin n × Bool) (Fin g) n
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Diagonal.CellEntries.Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin copies × Unit) Param Gadget
        (Nat.clog 2 (r*(2*d.val+1)+1)) M (term z))) ∧
      ∀ (E : Type*) [CommRing E] (values : Gadget → E)
        (x : Fin copies → (Fin r × Fin (publicWidth G)) → Bool),
        (∑ z, M.value (fun v a y => interpret values (term z v a y)) (fun p _ => x p.1 p.2)) =
        ∏ i, MvPolynomial.map (Int.castRingHom E) (∑ int : Edge → Bool,
          ∏ j, labelQuery d state (fun l => readInput (Function.uncurry (source G)) (x i) int (j,l))) := by
  obtain ⟨trees,ht,hv,_⟩ := batched_queries d state hn hg hr
  let c := verifier d trees
  let f := Function.uncurry (source G)
  let c' := Prewire.circuit (projection f) c
  let weight := weightedPin (m := n) (g := g) (r := r) (d := d)
  let w' : WeightSites n g r d → Edge ⊕ _ := fun j => Sum.inr (weight j)
  have hV := (rewire_volume f c weight (card_public_private_le G hedge)).trans hv
  obtain ⟨H,inst,term,words,eqv⟩ := tagged_verifier_bundle (Gadget := Gadget) c' w'
    (batchVolume n r) (q*(1+3*depth^3)) copies hV position (step q (depth+2))
    (inverse_letter q (depth+2)) (short_words q depth) finProdFinEquiv order (r*n) (free_slots_le G)
  refine ⟨H,inst,term,words,?_⟩
  intro E _ values x
  refine (eqv E values x).trans ?_
  apply Finset.prod_congr rfl
  intro i _
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  refine (rewire_value f c weight BooleanLayout.powerWeight (x i)).trans ?_
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  exact ht (fun j l => readInput f (x i) z (j,l))

/-- On the actual physical field values the rewired batch factor is the
substituted query product with each interior edge summed exactly once. -/
theorem wired_queries_actual {g : ℕ} (d : Fin n) (state : Fin g)
    (team : Fin (R+1)) (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :
    (∑ int : Edge → Bool, ∏ j, labelQuery d state (fun l =>
      readInput (Function.uncurry (source G)) (publicBits G team pin ext) int (j,l))) =
      ∑ int : Edge → Bool, ∏ j, labelQuery d state (G.word pin ext int team j) := by
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.prod_congr rfl
  intro j _
  exact congrArg (labelQuery d state) (funext (source_read G team pin ext z j))

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchWiredSubstitution
section
/-! # The initial physical team contraction in the residue diagonal

The exterior assignment is shared across both endpoints of each physical link.
Every team's interior handoff and sorter variables are already private to its
placed parse verifier. Reassembling these two classes of indices gives the exact
formal substituted polynomial of Section 11.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r t pins link inner k : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t pins link inner (k+1) Edge)

/-- Reindex the full substituted table contraction as the exterior sum
of the products of independent, interior-summed team query batches. -/
theorem substituted_wired_queries (s : ℕ) (E : Type*) [CommRing E] (pin : Fin pins → Bool) :
    Diagonal.substituted E k s G.slot pin =
      ∑ ext : Exterior R r link → Bool, ∏ team : Fin (R+1), MvPolynomial.map (Int.castRingHom E)
        (∑ int : Edge → Bool, ∏ j : Fin r, labelQuery (Fin.last k)
          (0 : ParseTable.State (Fin (k+1) × Bool) s) (G.word pin ext int team j)) := by
  let eqv := assignmentEquiv (R := R) (r := r) (link := link) (Edge := Edge)
  let value := fun links : Diagonal.Layout.Wire R r link Edge → Bool =>
    ∏ proc : Fin (R+1) × Fin r, MvPolynomial.map (Int.castRingHom E)
      (ParseTable.table _ k s (Diagonal.pairedQuery G.slot pin links proc))
  trans ∑ links, value links
  · unfold Diagonal.substituted
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro l _
    exact Finset.prod_congr (Finset.ext fun _ => by simp) fun _ _ => rfl
  rw [← eqv.sum_comp value, Fintype.sum_prod_type]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  simp only [map_sum,map_prod]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ints _
  dsimp only [value]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr (Finset.ext fun _ => by simp)
  intro u _
  apply Finset.prod_congr (Finset.ext fun _ => by simp)
  intro j _
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  exact (universal_table_query k s (fun i => (G.slot (u,j) i).read pin (assignments ext ints))).trans
    (congrArg (labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s))
      (G.read_eq pin ext ints u j))

/-- Choose the term family on the fixed physical template before selecting
the private literal tails. The routing, hidden assignment type, local tables
and unary locations serve every such tail, simultaneously for all live pins. -/
theorem tagged_before_literals {Gadget : Type} {D a K w e W : ℕ}
    (p : UniversalMachine.Program) (s q depth : ℕ)
    (fit : 2*((UniversalMachine.programPrefix p).length+(cutWidth (k+1)+a))+R*link+Wires.innerWidth r K w e W ≤ k+1)
    (hr : ((k+1)+s+2)^24 ≤ r)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    let wire := Wires.ownerSlots (r := r) (k := K) (w := w) (e := e) (W := W)
    let G₀ := tapeWiring p (fun _ _ (_ : Fin a) => false) wire pins link (k+1) fit
    let M := (wiredGrid G₀ q depth order position).repeatGrid (R+1)
    let Param := Diagonal.PairedParameters k s
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Diagonal.CellEntries.Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin (R+1) × Unit) Param Gadget
        (Nat.clog 2 (r*(2*k+1)+1)) M (term z))) ∧
      ∀ (free : Fin (R+1) → Fin r → Fin a → Bool) (E : Type*) [CommRing E] (values : Gadget → E)
        (pin : Fin pins → Bool),
        let G := tapeWiring p free wire pins link (k+1) fit
        (∑ ext : Exterior R r link → Bool, ∑ z, M.value (fun v b y => interpret values (term z v b y))
          (fun u _ => publicBits G u.1 pin ext u.2)) = Diagonal.substituted E k s G.slot pin := by
  intro wire G₀ M Param
  have hr0 : 0 < r := (Nat.pow_pos (by omega : 0 < (k+1)+s+2)).trans_le hr
  let d := Fin.last k
  let state : ParseTable.State (Fin (k+1) × Bool) s := 0
  obtain ⟨H,inst,term,words,eqv⟩ := tagged_wired_batch_bundle (Gadget := Gadget) G₀ q depth (R+1) d state rfl
    (by simp [Nat.mul_comm]) hr (tape_edges_le r K w e W hr0) order position
  refine ⟨H,inst,term,words,?_⟩
  intro free E _ values pin G
  rw [substituted_wired_queries]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  refine (eqv E values (fun u => publicBits G u pin ext)).trans ?_
  exact Finset.prod_congr rfl fun u _ =>
    congrArg (MvPolynomial.map (Int.castRingHom E)) (wired_queries_actual G d state u pin ext)

/-- On the physical tape wiring and actual sorter/handoff edge type, the sum
over the public exterior links of the repeated grid's hidden contraction equals
the entire substituted row polynomial, for every live pin and coefficient ring. -/
theorem tagged_tapeWiring_contraction {Gadget : Type} {D a K w e W : ℕ}
    (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool) (s q depth : ℕ)
    (fit : 2*((UniversalMachine.programPrefix p).length+(cutWidth (k+1)+a))+R*link+Wires.innerWidth r K w e W ≤ k+1)
    (hr : ((k+1)+s+2)^24 ≤ r)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    let G := tapeWiring p free (Wires.ownerSlots (k := K) (w := w) (e := e) (W := W)) pins link (k+1) fit
    let M := (wiredGrid G q depth order position).repeatGrid (R+1)
    let Param := Diagonal.PairedParameters k s
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Diagonal.CellEntries.Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin (R+1) × Unit) Param Gadget
        (Nat.clog 2 (r*(2*k+1)+1)) M (term z))) ∧
      ∀ (E : Type*) [CommRing E] (values : Gadget → E) (pin : Fin pins → Bool),
        (∑ ext : Exterior R r link → Bool, ∑ z, M.value (fun v b y => interpret values (term z v b y))
          (fun u _ => publicBits G u.1 pin ext u.2)) = Diagonal.substituted E k s G.slot pin := by
  obtain ⟨H,inst,term,words,eqv⟩ :=
    tagged_before_literals (pins := pins) (Gadget := Gadget) p s q depth fit hr order position
  exact ⟨H,inst,term,words,eqv free⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end
