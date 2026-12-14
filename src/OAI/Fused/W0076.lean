-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0059
import OAI.Fused.B0197x1
import OAI.Fused.B0199
import OAI.Fused.W0016
import OAI.Fused.B0321x1
import OAI.Fused.W0019
import OAI.Fused.B0340x0
import OAI.Fused.W0038
import OAI.Fused.B0369x1
import OAI.Fused.W0035
import OAI.Fused.B0365
import OAI.Fused.B0376x0
import OAI.Fused.W0057
import OAI.Fused.B0374x0
import OAI.Fused.B0301x2

-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeSelectedSize
section
/-! # The actual padded cube dimensions in the arena word estimate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Physical

/-- A singleton comes from one ordered pair of labels and one padded bit.
Restricting to pairs which share a symbol can only reduce this cardinality. -/
theorem singleSlots_le (n d blocks bc : ℕ) : Fintype.card (SingleSlot n d blocks bc) ≤ padded n d blocks bc := by
  classical
  have sub := Fintype.card_subtype_le
    (fun p : Label (n+1) d × Label (n+1) d ↦ ¬∀ i, p.1 i ≠ p.2 i)
  have q := Nat.mul_le_mul_right (blocks*bc) sub
  simpa only [SingleSlot,Fintype.card_prod,Fintype.card_fin,Label,Fintype.card_fun,padded,pow_two,
    Nat.mul_comm (blocks*bc)] using q

/-- The declaration cap written in the physical header is bounded in terms
of the actual block count and label alphabet. -/
theorem declaration_le (n d blocks b h s : ℕ) :
    declarationCap n d blocks b h s ≤
      blocks*(d^(n+1))^2*(h*s) + blocks*(h*b)*(d^(n+1))^2 := by
  have count := packet_count n d blocks 1
  have p : Fintype.card (Packet n d blocks) ≤ blocks*(d^(n+1))^2 := by
    simpa only [padded,Nat.mul_one] using (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^n*1)).trans count
  exact Nat.add_le_add (Nat.mul_le_mul_right (h*s) p) (singleSlots_le n d blocks (h*b))

/-- The selected uniform block count is at most four times the integral
exterior-volume budget. This applies before the summand and profile are chosen. -/
theorem blocksFor_le_four (traffic bc Z : ℕ) :
    blocksFor (traffic:ℝ) bc Z ≤ 4*traffic := by
  unfold blocksFor
  apply Nat.ceil_le.mpr
  push_cast
  by_cases h : bc*Z^2=0
  · have zero : (bc:ℝ)*(Z:ℝ)^2=0 := by exact_mod_cast h
    rw [zero,div_zero]
    positivity
  · have pos : 0 < ((bc*Z^2:ℕ):ℝ) := by exact_mod_cast Nat.zero_lt_of_ne_zero h
    have one : 1 ≤ ((bc*Z^2:ℕ):ℝ) := by exact_mod_cast Nat.zero_lt_of_ne_zero h
    push_cast at pos one
    apply (div_le_iff₀ pos).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left one (show 0 ≤ 4*(traffic:ℝ) by positivity)

variable {ι : Type*} {scale : ι → ℕ}

/-- The geometry allocator supplies the base; the selected square arrays,
declared cap and packet/singleton dimensions need no independent room oracle. -/
theorem selected_arena (base symbols traffic cells cables maxRows teams stride profile : ι → ℕ)
    (n b h K s : ℕ) (addr : Poly scale base) (d : Poly scale symbols) (V : Poly scale traffic)
    (cc : Poly scale cells) (ce : Poly scale cables) (cap : Poly scale maxRows)
    (R : Poly scale teams) (str : Poly scale stride) :
    let B := fun i ↦ blocksFor (traffic i : ℝ) (h*b) ((symbols i)^(n+1))
    let stat := fun i ↦ (⟨base i,symbols i,n+1,B i,profile i,declarationCap n (symbols i) (B i) b h s⟩ :
      CubeHeaderInstall.Inputs)
    Poly scale (fun i ↦ (⟨stat i,n,b,h,K,s,cells i,cables i,maxRows i,teams i,stride i⟩ : Layout).stop) := by
  intro B stat
  have hB : Poly scale B := ((Poly.const 4).mul V).mono (fun i ↦ blocksFor_le_four ..)
  have z := (d.pow (n+1)).pow 2
  have caps : Poly scale (fun i ↦ declarationCap n (symbols i) (B i) b h s) :=
    (((hB.mul z).mul (Poly.const (h*s))).add ((hB.mul (Poly.const (h*b))).mul z)).mono
      (fun i ↦ declaration_le ..)
  exact LengthBounds.arena stat cells cables maxRows teams stride
    ⟨addr,d,Poly.const _,hB,caps,cc,ce,cap,R,str⟩ n b h K s

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeSelectedRoom
section
/-! # A uniform numerical room theorem for the selected native cube arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Physical Filter

/-- Source quantities available before selecting a terminal history. The two
rounded widths are computed by `selected` and never supplied independently. -/
structure Sizes where
  /-- End of the real geometry output. -/
  base : ℕ
  /-- Coordinate alphabet. -/
  symbols : ℕ
  /-- Complete exterior volume allowance, namely the number of teams times the exterior capacity. -/
  traffic : ℕ
  /-- Length-only final cell slots. -/
  cells : ℕ
  /-- Length-only final cable slots. -/
  cables : ℕ
  /-- Emitted literal and shared-row capacity. -/
  maxRows : ℕ
  /-- Actual number of teams. -/
  teams : ℕ
  /-- Host-bank stride. -/
  cellStride : ℕ
  /-- Length-only profile prefix. -/
  profile : ℕ

/-- The exact allocation with the paper's ceiling and its true declaration cap. -/
noncomputable def Sizes.selected (p : Sizes) (n b h K s : ℕ) : Layout :=
  let B := blocksFor (p.traffic:ℝ) (h*b) (p.symbols^(n+1))
  let H := (⟨p.base,p.symbols,n+1,B,p.profile,declarationCap n p.symbols B b h s⟩ :
    CubeHeaderInstall.Inputs)
  ⟨H,n,b,h,K,s,p.cells,p.cables,p.maxRows,p.teams,p.cellStride⟩

/-- A single upper envelope on the eight primitive size numbers of the allocation. -/
def Sizes.Le (p : Sizes) (z : ℕ) : Prop :=
  p.base≤z ∧ p.symbols≤z ∧ p.traffic≤z ∧ p.cells≤z ∧ p.cables≤z ∧ p.maxRows≤z ∧
    p.teams≤z ∧ p.cellStride≤z

/-- One exponent covers every eligible input, independently of the public
allocation, literal contents, team count and realized history. -/
theorem uniform_exponent (n b h K s : ℕ) : ∃ e : ℕ, ∀ (z : ℕ) (p : Sizes), p.Le z →
    (p.selected n b h K s).stop ≤ (z+2)^e := by
  let I := (z : ℕ) × {p : Sizes // p.Le z}
  let z : I → ℕ := Sigma.fst
  let p : I → Sizes := fun i ↦ i.2.val
  have bounded (f : Sizes → ℕ) (H : ∀ i : I, f (p i) ≤ z i) : Poly z (fun i ↦ f (p i)) :=
    ⟨1,fun i ↦ (H i).trans (by simp)⟩
  have real := selected_arena (fun i ↦ (p i).base) (fun i ↦ (p i).symbols) (fun i ↦ (p i).traffic)
    (fun i ↦ (p i).cells) (fun i ↦ (p i).cables) (fun i ↦ (p i).maxRows) (fun i ↦ (p i).teams)
    (fun i ↦ (p i).cellStride) (fun i ↦ (p i).profile) n b h K s
    (bounded _ fun i ↦ i.2.property.1) (bounded _ fun i ↦ i.2.property.2.1)
    (bounded _ fun i ↦ i.2.property.2.2.1) (bounded _ fun i ↦ i.2.property.2.2.2.1)
    (bounded _ fun i ↦ i.2.property.2.2.2.2.1) (bounded _ fun i ↦ i.2.property.2.2.2.2.2.1)
    (bounded _ fun i ↦ i.2.property.2.2.2.2.2.2.1) (bounded _ fun i ↦ i.2.property.2.2.2.2.2.2.2)
  obtain ⟨e,he⟩ := real
  exact ⟨e,fun U P hp ↦ he ⟨U,P,hp⟩⟩

/-- On the diagonal's positive batch sizes, any fixed polynomial envelope on
the true primitive quantities gives room for the whole concrete memory layout.
The cutoff precedes the batch length, public arrays and profile. -/
theorem eventually_selected_word (n b h K s B D E : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ (r : ℕ) (p : Sizes), 1≤r → p.Le (B*(r*t+1)^D) →
      (p.selected n b h K s).stop < 2^((TeamScales.logWidth r t)^(E+2)) := by
  obtain ⟨e,he⟩ := uniform_exponent n b h K s
  filter_upwards [Diagonal.eventually_polynomial_words ((B+2)^e) (D*e) E] with t word
  intro r p hr hp
  let X := (r*t+1)^D
  have pos : 1≤X := Nat.one_le_pow _ _ (by omega)
  have extra : B*X+2≤(B+2)*X := by rw [Nat.add_mul]; omega
  have up := (he _ p hp).trans (Nat.pow_le_pow_left extra e)
  rw [mul_pow] at up
  exact up.trans_lt (by simpa only [X,← pow_mul] using word r hr)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedArenaRate
section
/-! # A single word bound for the routed signed task, tally and entry arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open DiagonalTallyAllocation Filter

/-- All addresses after the fixed finite cube tables fit a fixed cubic
polynomial in the actual source-format and sparse window maxima. -/
theorem Layout.end_le (l : Layout) (W u v k q : ℕ) (report : l.p.report.Le q)
    (cells : l.cube.cells ≤ q) (teams : l.cube.teams ≤ q) (cables : l.cube.cables ≤ q)
    (rows : l.cube.maxRows ≤ q) (params : l.p.parameters ≤ q)
    (scratch : l.p.scratchStride ≤ q) (burst : l.p.burstStride ≤ q)
    (word : W ≤ q) (query : u ≤ q) (guess : v ≤ q) (gates : k ≤ q) :
    l.endAddress W u v k ≤ CubeConstants.arenaEnd l.cube.stop l.id + 192*(q+1)^3 := by
  let x := CubeConstants.arenaEnd l.cube.stop l.id
  have fr : l.before.start ≤ x+32*(q+1)^2 :=
    l.fragments.polynomial_room cables rows cells scratch
  have pr : l.before.limit ≤ l.before.start+23*(q+1)^2 := l.before.polynomial_room report
  have stages : l.after.start = l.before.limit + 3*l.cube.cells+7*l.cube.cells+
      l.p.scratchStride*l.cube.cells+l.p.burstStride*l.cube.cells := rfl
  have hr := l.after.polynomial_room (K:=q) report
  have pair := Nat.mul_le_mul scratch cells
  have bpair := Nat.mul_le_mul burst cells
  have op : l.p.report.operands ≤ q*q+q+q := by
    unfold Bounds.operands
    have cg := Nat.mul_le_mul report.cells report.gadgets
    have hu := report.uses
    have hv := report.vertices
    omega
  have dim : l.dim ≤ 2*q := by unfold Layout.dim; have := report.gadgets; omega
  have td := Nat.mul_le_mul teams dim
  have dw := Nat.mul_le_mul dim word
  change l.after.fresh+2*l.p.report.operands+l.dim+l.cube.teams*l.dim+l.dim+l.dim+1+
    l.dim*W+1+2+u+v+k+(6+3*k+u) ≤ x + 192*(q+1)^3
  nlinarith only [fr,pr,hr,stages,pair,bpair,op,dim,td,dw,cells,query,guess,gates,
    Nat.zero_le (q*q*q),Nat.zero_le (q*q),Nat.zero_le q]

variable {ι : Type*} {scale : ι → ℕ}

/-- The numeric inputs may range over different histories and batch sizes. The
two envelopes here cover the preceding arena and the input/output dimensions.
The concrete final address has one exponent over the entire family. -/
theorem polynomial_end (L : ι → Layout) (W u v k q : ι → ℕ)
    (base : CubeArena.Poly scale (fun i ↦ CubeConstants.arenaEnd (L i).cube.stop (L i).id))
    (bound : CubeArena.Poly scale q) (report : ∀ i,(L i).p.report.Le (q i))
    (scalar : ∀ i, (L i).cube.cells ≤ q i ∧ (L i).cube.teams ≤ q i ∧ (L i).cube.cables ≤ q i ∧
      (L i).cube.maxRows ≤ q i ∧ (L i).p.parameters ≤ q i ∧ (L i).p.scratchStride ≤ q i ∧
      (L i).p.burstStride ≤ q i ∧ W i ≤ q i ∧ u i ≤ q i ∧ v i ≤ q i ∧ k i ≤ q i) :
    CubeArena.Poly scale (fun i ↦ (L i).endAddress (W i) (u i) (v i) (k i)) := by
  apply (base.add ((CubeArena.Poly.const 192).mul ((bound.add (CubeArena.Poly.const 1)).pow 3))).mono
  intro i
  obtain ⟨c,r,m,rows,par,sc,bu,hw,hq,hv,hk⟩ := scalar i
  exact (L i).end_le _ _ _ _ _ (report i) c r m rows par sc bu hw hq hv hk

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedSelectedRoom
section
/-! # A single physical word for all selected signed-stage memory addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Tally Filter

/-- Common scalar bounds for the true report dimensions, sparse encodings
and final residue circuit, independent of the observed operand counts. -/
structure Layout.ScalarRoom (l : Layout) (W u v gates S : ℕ) : Prop where
  /-- All report maxima, including full source slots and checked owned vertices. -/
  reports : l.p.report.Le S
  /-- Curve parameter count. -/
  parameters : l.p.parameters ≤ S
  /-- Private argument scratch stride, also bounding the sparse exterior encoding. -/
  scratch : l.p.scratchStride ≤ S
  /-- Maximum private burst window. -/
  burst : l.p.burstStride ≤ S
  /-- Machine word width. -/
  word : W ≤ S
  /-- Number of input pins in the selected residue circuit. -/
  query : u ≤ S
  /-- Number of free residue choices. -/
  choices : v ≤ S
  /-- Number of actual supplied Boolean gates. -/
  gates : gates ≤ S

/-- Every native stage through the final actual residue reader has its entire
address space below the physical word bound. The same cutoff works for all
batch sizes and length-only public layouts at the selected geometric and
curve-size ceilings. -/
theorem eventually_signed_word (n b h K s C D E : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let S := C*(r*t+1)^D
      ∀ (p : CubeArena.Sizes) (l : Layout) (W u v gates : ℕ), p.Le S →
        l.cube = p.selected n b h K s → l.ScalarRoom W u v gates S →
        l.endAddress W u v gates < 2^((TeamScales.logWidth r t)^(E+2)) := by
  obtain ⟨e,he⟩ := CubeArena.uniform_exponent n b h K s
  let table := 2+(CubeConstants.recipes n b h K s).length+2^(argumentWidth n b h K s)
  let A := (C+2)^e+table+192*(C+1)^3
  let F := max (D*e) (D*3)
  filter_upwards [Diagonal.eventually_polynomial_words A F E] with t room
  intro r hr S p l W u v gates sizes geometry fit
  let z := r*t+1
  let P := z^D
  have zp : 0 < z := by dsimp [z]; omega
  have hp : 1 ≤ P := Nat.one_le_pow _ _ zp
  have xs : S+2 ≤ (C+2)*P := by change C*P+2 ≤ _; rw [Nat.add_mul]; omega
  have ys : S+1 ≤ (C+1)*P := by change C*P+1 ≤ _; rw [Nat.add_mul]; omega
  have cubed : l.cube.stop ≤ (C+2)^e*z^F := by
    rw [geometry]
    have q := (he S p sizes).trans (Nat.pow_le_pow_left xs e)
    rw [mul_pow] at q
    exact q.trans (Nat.mul_le_mul_left _ (show P^e≤z^F by
      dsimp only [P,F]; rw [← pow_mul]; exact Nat.pow_le_pow_right zp (le_max_left _ _)))
  have cost : 192*(S+1)^3 ≤ (192*(C+1)^3)*z^F := by
    have q := Nat.pow_le_pow_left ys 3
    rw [mul_pow] at q
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (q.trans (Nat.mul_le_mul_left _ (show P^3≤z^F by
      dsimp only [P,F]; rw [← pow_mul]; exact Nat.pow_le_pow_right zp (le_max_right _ _))))
  have shapes : l.cube.n=n ∧ l.cube.b=b ∧ l.cube.h=h ∧ l.cube.K=K ∧ l.cube.s=s := by
    rw [geometry]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  have size : CubeConstants.arenaEnd l.cube.stop l.id = l.cube.stop+table := by
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase,CubeConstants.ids,List.length_ofFn,
      shapes.1,shapes.2.1,shapes.2.2.1,shapes.2.2.2.1,shapes.2.2.2.2,table,Nat.add_assoc]
  have counts : l.cube.cells ≤ S ∧ l.cube.teams ≤ S ∧ l.cube.cables ≤ S ∧ l.cube.maxRows ≤ S := by
    rw [geometry]; exact ⟨sizes.2.2.2.1,sizes.2.2.2.2.2.2.1,sizes.2.2.2.2.1,sizes.2.2.2.2.2.1⟩
  have actual := l.end_le W u v gates S fit.reports counts.1 counts.2.1 counts.2.2.1 counts.2.2.2
    fit.parameters fit.scratch fit.burst fit.word fit.query fit.choices fit.gates
  rw [size] at actual
  have constant : table ≤ table*z^F := Nat.le_mul_of_pos_right _ (Nat.pow_pos zp)
  apply (actual.trans _).trans_lt (room r hr)
  change _ ≤ A*z^F
  dsimp only [A]
  rw [Nat.add_mul,Nat.add_mul]
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomParameters
section
/-! # Length-only parameters for the physical signed-task allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube.Tally DiagonalTallyAllocation
open private small_width from OAI.Fused.B0321x0

/-- Addresses and lengths supplied by the public geometry compiler for its
primary descriptor sort and marked bottom-bundle sort. -/
structure GeometryDirectories where
  /-- Absolute start of the physically sorted primary descriptor words. -/
  sorted : ℕ
  /-- Padded length preceding the primary inverse-ordinal directory. -/
  padded : ℕ
  /-- First raw ordinal of the exclusive cell stop markers. -/
  stops : ℕ
  /-- Absolute word bank of the secondary marked-bundle sort. -/
  bundlePayload : ℕ
  /-- Absolute bank of the secondary inverse row ordinals. -/
  bundleInverse : ℕ

/-- Report arrays are sized from the global original bundle roster, its
single-copy site bound, the exact source power-slot count and the actual
candidate vertex directory. -/
noncomputable def reportBounds (cube : CubeArena.Layout) (bundles marked params expBits gadgets w : ℕ) : Bounds :=
  ⟨cube.cells,bundles,marked,cube.teams*(params*expBits),gadgets,w,cube.vertexCap,
    argumentWidth cube.n cube.b cube.h cube.K cube.s,bundles*(9*marked+6)⟩

/-- Control values for the real fixed descriptor layout. The reserved
quadratic gap precedes the opaque descriptions in each supplied bank. -/
noncomputable def physicalParameters (cube : CubeArena.Layout) (g : GeometryDirectories)
    (n bundles marked params expBits gadgets w header body : ℕ) : Parameters where
  report := reportBounds cube bundles marked params expBits gadgets w
  sorted := g.sorted
  padded := g.padded
  stops := g.stops
  bundlePayload := g.bundlePayload
  bundleInverse := g.bundleInverse
  privateGap := n^2
  scratchStride := scratchWindow n
  burstStride := burstWindow n
  siteWidth := header
  bodyCap := body
  parameters := params

/-- The directory bound covers all real supplemental records of an assigned
cell, including the length-six base record for each retained bundle. -/
theorem report_supplement (cube : CubeArena.Layout) (bundles marked params expBits gadgets w : ℕ)
    {C : ℕ} (owner : Fin bundles → Fin C) (cell : Fin C) (source : Fin bundles → DiagonalTallyCellReports.ReportBundle)
    (room : ∀ i, (source i).positions.length ≤ marked) :
    DiagonalTallyCellReports.supplementWords ((Packing.BundleDirectory.sourceRows owner cell.val).map source) ≤
      (reportBounds cube bundles marked params expBits gadgets w).supplementStride := by
  apply (DiagonalTallyCellReports.supplementWords_le _ marked ?_).trans
  · apply Nat.mul_le_mul_right
    simpa only [List.length_map,List.length_finRange,Packing.BundleDirectory.sourceRows] using
      (List.length_filter_le (l:=List.finRange bundles) (p:=fun i => decide ((owner i).val=cell.val)))
  · intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact room i

/-- Genuine per-cell exterior extent certified by the private parser fits
the allocated gap for its report and use tail. -/
theorem report_tail_in_gap {n ext : ℕ} (f : SparseExterior.Field) (hn : 1≤n)
    (room : f.width+f.tail.length≤ext) (small : ext≤TeamScales.width n (1/4)) : f.tail.length ≤ n^2 := by
  exact ((Nat.le_add_left ..).trans (room.trans (small.trans (small_width hn (1/4) (by norm_num))))).trans
    (Nat.le_self_pow (by decide) _)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomRate
section
/-! # Uniform polynomial size of the chosen signed report and task windows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Tally

private theorem vertex_before_stop (c : CubeArena.Layout) : c.vertexCap ≤ c.stop := by
  obtain ⟨_,_,v,p,b,s⟩ := c.separated
  omega

/-- A single polynomial envelope covers the chosen geometry, all report
slots and the private scratch and burst windows. The coefficients depend
only on the fixed cube format. -/
theorem parameters_polynomial (dim b h K sym : ℕ) :
    ∃ C D : ℕ, ∀ (n z : ℕ) (p : CubeArena.Sizes), 1 ≤ z → n+1 ≤ z → p.Le (4*z^2) →
      let arena := p.selected dim b h K sym
      ∀ (id : TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ) (g : GeometryDirectories)
        (bundles marked params expBits gadgets w header body u v gates : ℕ),
        bundles ≤ z → marked ≤ 2*(4*z)^60 → p.teams*(params*expBits) ≤ z →
        params ≤ z → gadgets ≤ z → w ≤ z → u ≤ z → v ≤ z → gates ≤ z →
        let l : Layout := ⟨arena,id,physicalParameters arena g n bundles marked params expBits gadgets w header body⟩
        p.Le (C*z^D) ∧ l.ScalarRoom w u v gates (C*z^D) := by
  obtain ⟨e,stop⟩ := CubeArena.uniform_exponent dim b h K sym
  let D := max 61 (2*e)
  let C := max (max 8 (6^e)) (max (18*4^60+6) (argumentWidth dim b h K sym))
  refine ⟨C,D,?_⟩
  intro n z p hz hn source arena id g bundles marked params expBits gadgets w header body u v gates
    bundle mark uses par labels hw hu hv hg l
  let scale := z^D
  have c8 : 8 ≤ C := (le_max_left ..).trans (le_max_left ..)
  have c6 : 6^e ≤ C := (le_max_right ..).trans (le_max_left ..)
  have cs : 18*4^60+6 ≤ C := (le_max_left ..).trans (le_max_right ..)
  have cw : argumentWidth dim b h K sym ≤ C := (le_max_right ..).trans (le_max_right ..)
  have e61 : 61 ≤ D := le_max_left ..
  have e2 : 2*e ≤ D := le_max_right ..
  have raises (a : ℕ) (leD : a ≤ D) : z^a ≤ scale := Nat.pow_le_pow_right hz leD
  have pos : 1 ≤ scale := Nat.one_le_pow _ _ hz
  have linear : z ≤ scale := by simpa using raises 1 (by omega)
  have quadratic := raises 2 (by omega)
  have const : 4*scale ≤ C*scale := Nat.mul_le_mul_right _ (show 4 ≤ C from le_trans (by decide : 4≤8) c8)
  have simple := (Nat.le_mul_of_pos_left scale (lt_of_lt_of_le (by decide : 0<8) c8))
  have thin := linear.trans simple
  have small := (Nat.mul_le_mul_left 4 quadratic).trans const
  have bits := Nat.le_mul_of_pos_right (argumentWidth dim b h K sym) (show 0<scale by omega)
  have width : argumentWidth dim b h K sym ≤ C*scale := bits.trans
    (Nat.mul_le_mul_right _ cw)
  have p2 : 1 ≤ z^2 := Nat.one_le_pow _ _ hz
  have A : 4*z^2+2 ≤ 6*z^2 := by omega
  have V := (vertex_before_stop arena).trans ((stop _ p source).trans (Nat.pow_le_pow_left A e))
  rw [Nat.mul_pow,←pow_mul] at V
  have vertex := V.trans (Nat.mul_le_mul c6 (raises _ e2))
  rw [Nat.mul_pow] at mark
  have mBound : marked ≤ (2*4^60)*z^60 := by rwa [Nat.mul_assoc]
  have markedRoom := mBound.trans (Nat.mul_le_mul (le_trans (by decide : 2*4^60≤18*4^60+6) cs) (raises 60 (by omega)))
  have z60 : 1 ≤ z^60 := Nat.one_le_pow _ _ hz
  have add : 9*marked+6 ≤ (18*4^60+6)*z^60 := by rw [Nat.add_mul]; omega
  have supp := Nat.mul_le_mul bundle add
  rw [show z*((18*4^60+6)*z^60)=(18*4^60+6)*z^61 by ring] at supp
  have finalSupp := supp.trans (Nat.mul_le_mul cs (raises 61 e61))
  have cell := source.2.2.2.1.trans small
  obtain ⟨ab,sy,tr,ce,ca,ro,te,st⟩ := source
  refine ⟨⟨ab.trans small,sy.trans small,tr.trans small,ce.trans small,ca.trans small,ro.trans small,
    te.trans small,st.trans small⟩,⟨?_,par.trans thin,?_,?_,hw.trans thin,hu.trans thin,hv.trans thin,hg.trans thin⟩⟩
  · exact ⟨cell,bundle.trans thin,markedRoom,uses.trans thin,labels.trans thin,hw.trans thin,vertex,width,finalSupp⟩
  · exact (Nat.pow_le_pow_left hn 2).trans (quadratic.trans simple)
  · exact hn.trans thin

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomDirectories
section
/-! # The five selected geometry addresses as actual output columns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open CellPacketGeometry

/-- Read addresses in the joint private-packet geometry and the marked
bundle sort. The former starts after both banks of the public-word sort.
The latter starts after the 37 scalar controls and their preceding
additional output columns. -/
def GeometryDirectories.published (wordBase publicBits descriptorBits cells chunks
    control preceding bundleBits : ℕ) : GeometryDirectories where
  sorted := descriptorBank wordBase publicBits
  padded := 2^descriptorBits
  stops := cells+3*chunks
  bundlePayload := control+37+preceding
  bundleInverse := control+37+preceding+2^bundleBits

/-- The actual first and exclusive-stop ordinals used by the primary
task builder are the two markers of this same descriptor-sort section. -/
theorem GeometryDirectories.published_markers {cells chunks d : ℕ}
    (wordBase publicBits control preceding bundleBits : ℕ) (c : Fin cells)
    (fit : cells+(Schema.coords chunks).length+cells≤2^d) :
    let g := GeometryDirectories.published wordBase publicBits d cells chunks control preceding bundleBits
    g.sorted+g.padded+c.val=descriptorBank wordBase publicBits+2^d+(Markers.start fit c).val ∧
    g.sorted+g.padded+(g.stops+c.val)=descriptorBank wordBase publicBits+2^d+(Markers.stop fit c).val ∧
      g.stops+cells≤g.padded := by
  rw [Schema.coords_length] at fit
  simp only [published,Markers.start,Markers.stop,Schema.coords_length,fit,and_self]

/-- Both read bases of the native six-word retained-bundle directory are
the physically emitted payload and inverse banks. -/
theorem GeometryDirectories.published_bundle (wordBase publicBits descriptorBits cells chunks
    control preceding bundleBits : ℕ) :
    let g := GeometryDirectories.published wordBase publicBits descriptorBits cells chunks control preceding bundleBits
    g.bundlePayload=control+37+preceding ∧ g.bundleInverse=g.bundlePayload+2^bundleBits := ⟨rfl,rfl⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomReportRows
section
/-! # Source rows and unary uses in the selected signed report allocation

Original bundle ordinals enumerate a leaf and a seed-grid tile. The one-copy
mark list is the sidecar read from that tile's true compact packet. Repeating
those marks for every genuine original copy counts exactly one occurrence for
each batch, grammar label and exponent place before filtering by final owner.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports DiagonalTallyAllocation RoutingISA.SignedTaskArena
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical BigOperators

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    {N leaves copies : ℕ}
    (wits : Fin leaves → WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : ∀ i, ((wits i).routedFine position).Site ↪ Fin s)
    (edges : ∀ i, ((wits i).routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    (slot base : Fin N → ℕ) (bank : Fin N → ℕ → Bool)

local notation "V" => (Fin q → Deck (depth+2))
local notation "marked" => seedSiteCapacity n r q depth
local notation "expBits" => Nat.clog 2 (r*(2*d.val+1)+1)
local notation "Label" => GrammarLabel (Fin n × Bool) (Fin g) n

/-- Each actual source ordinal carries its original leaf's own routed seed
box, opaque factor body, sidecar, repetition and receiving-bank bits. -/
noncomputable abbrev physicalReportRow (j : Fin N) : ReportBundle :=
  let i := (origin j).1
  (wits i).seedUseBundle position code (sites i) (edges i) ports channels groups (origin j).2
    (slot j) (base j) copies (bank j)

local notation "source" => physicalReportRow (copies:=copies) wits position origin code sites edges
  ports channels groups slot base bank

/-- The original bundle count, the one-copy mark bound, and the global
expanded use count hold for independent choices of every leaf witness. -/
theorem physicalReportInventory :
    N = leaves*GridHosts.tileCount q depth ∧ (∀ j, (source j).positions.length ≤ marked) ∧
    (∑ j, (source j).useCount) = leaves*Fintype.card Label*expBits*copies := by
  have count : N=leaves*GridHosts.tileCount q depth := by
    simpa only [Fintype.card_prod,Fintype.card_fin,GridHosts.tileCount] using Fintype.card_congr origin
  refine ⟨count,fun j => (wits (origin j).1).seedPositions_length position code (sites _) (edges _) ports _,?_⟩
  let next (i : Fin leaves) (v : V) := 3*marked + Inherited.incoming ((wits i).seedGrouped position) v
  let uses (z : Fin leaves × V) :=
    ((wits z.1).sidecarPositions position code (sites z.1) (edges z.1) ports z.2 (next z.1 z.2)).length*copies
  change (∑ j, uses (origin j)) = _
  rw [origin.sum_comp uses,Fintype.sum_prod_type]
  exact sidecar_total_witnesses position code ports leaves copies wits sites edges next

variable (arena : RoutingISA.CubeArena.Layout) {H : ℕ}
    (teamNumbers : Fin leaves × Fin copies ↪ Fin arena.teams) (params : GrammarLabel (Fin n × Bool) (Fin g) n ↪ Fin H)
    (gadgets word : ℕ)
local notation "bound" => reportBounds arena (leaves*GridHosts.tileCount q depth) marked H expBits gadgets word

include teamNumbers params in
/-- All source-side premises of the native report allocator hold for the
actual seed rows and the selected physical reservation. In particular every
retained bundle contributes its six fixed supplemental words even if empty. -/
theorem physicalReportRows_room (owner : Fin N → Fin arena.cells) :
    N=(bound).bundles ∧ (∀ j, (source j).positions.length ≤ (bound).marked) ∧
    (∑ j, (source j).useCount) ≤ (bound).uses ∧
    ∀ cell : Fin arena.cells, supplementWords ((BundleDirectory.sourceRows owner cell.val).map source) ≤
      (bound).supplementStride := by
  obtain ⟨count,marks,total⟩ := physicalReportInventory (copies:=copies) wits position origin code sites
    edges ports channels groups slot base bank
  have teams : leaves*copies ≤ arena.teams := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_embedding teamNumbers
  have pars : Fintype.card Label ≤ H := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding params
  refine ⟨count,marks,?_,?_⟩
  · rw [total]
    calc
      leaves*Fintype.card Label*expBits*copies = (leaves*copies)*(Fintype.card Label*expBits) := by ring
      _ ≤ arena.teams*(H*expBits) := Nat.mul_le_mul teams (Nat.mul_le_mul_right _ pars)
  · intro cell
    have supp := report_supplement arena N marked H expBits gadgets word owner cell source marks
    change _ ≤ (leaves*GridHosts.tileCount q depth)*(9*marked+6)
    change _ ≤ N*(9*marked+6) at supp
    exact count ▸ supp

include teamNumbers params in
/-- The physical signed layout and retained original row directory supply the
report scanner's complete allocation certificate. The receiving hypothesis
is the actual bank width of each named local cell. -/
theorem physicalReportAllocation (task : Layout) (geometry : task.cube=arena)
    (chosen : task.p.report=bound) (banks : RoutingISA.CellBanks.Layout)
    (bankCells : banks.cells=arena.cells) (bankBase : banks.bankStart=arena.cellBank)
    (bankWidth : banks.stride=arena.cellStride) (frame control header body zeroAddr : ℕ)
    (lower : frame+96 ≤ arena.cellBank) (owner : Fin N → Fin arena.cells)
    (team : Fin arena.cells → ℕ) (current : ℕ)
    (cs : List (ReportCell (reportLayout task.before task.after frame control H header body zeroAddr)))
    (cells : Fin cs.length ≃ {v : Fin arena.cells // team v=current})
    (numbers : ∀ i, cs[i].number=(cells i).val.val)
    (grouped : ∀ i : Fin cs.length, cs[i].bundles=(BundleDirectory.sourceRows owner (cells i).val.val).map source)
    (receive : ∀ c∈cs, c.external=banks.bank c.number ∧ c.supplied+c.tailWidth ≤ banks.stride) :
    ReportAllocation task.before task.after banks (reportLayout task.before task.after frame control H header body zeroAddr)
      cs task.after.reportCursor := by
  obtain ⟨cnt,marks,uses,supp⟩ := physicalReportRows_room wits position origin code sites edges ports
    channels groups slot base bank arena teamNumbers params gadgets word owner
  have cellsEq : task.before.bound.cells=arena.cells := congrArg Bounds.cells chosen
  have before : banks.bankStart+banks.cells*banks.stride ≤ task.before.start := by
    rw [bankBase,bankCells,bankWidth]
    change arena.stop ≤ _
    rw [← geometry]
    apply LE.le.trans _ task.constants_le_before
    unfold RoutingISA.CubeConstants.arenaEnd RoutingISA.CubeConstants.idBase
    omega
  have after : task.before.limit ≤ task.after.start := by
    change _ ≤ task.before.limit+3*task.cube.cells+7*task.cube.cells+
      task.p.scratchStride*task.cube.cells+task.p.burstStride*task.cube.cells
    omega
  apply ReportAllocation.of_sourceRows task.before task.after banks frame control H header body zeroAddr cs
    cellsEq.ge owner team current cells source numbers grouped (bankCells.trans cellsEq.symm) rfl
    (bankBase.symm ▸ lower) before after receive
  · rw [show task.before.bound=bound from chosen]; exact supp
  · rw [show task.after.bound=bound from chosen]; exact cnt.le
  · rw [show task.after.bound=bound from chosen]; exact marks
  · rw [show task.after.bound=bound from chosen]; exact uses

/-- Instantiate the original power-slot injection for the canonical single
seed witness and the actual stable final-owner enumeration. No report bits
are spent a second time when several seeds end in the same final cell. -/
noncomputable def retainedOwnedPowerEmbedding
    (W : WiredWitness G d D q depth order state)
    (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (owner : Fin N → Fin arena.cells) (team : Fin arena.cells → ℕ) (current : ℕ)
    {l : ReportLayout} (cs : List (ReportCell l)) (cells : Fin cs.length ≃ {v : Fin arena.cells // team v=current})
    (ordered : ∀ i : Fin cs.length, cs[i].bundles = (BundleDirectory.sourceRows owner (cells i).val.val).map
      (W.retainedBundle (copies:=copies) position origin code siteID edgeID ports channels groups slot base bank)) :
    ((v : {v : Fin arena.cells // team v=current}) × UsePositions ((BundleDirectory.sourceRows owner v.val.val).map
      (W.retainedBundle (copies:=copies) position origin code siteID edgeID ports channels groups slot base bank))) ↪
      PowerSlot (Fin arena.teams) (Fin H) expBits :=
  W.ownedPowerEmbedding position origin code siteID edgeID ports (W.retainedReportStart position origin)
    (W.retainedBundle (copies:=copies) position origin code siteID edgeID ports channels groups slot base bank)
    (fun _ => rfl) owner team current cs cells ordered (fun _ => rfl) teamNumbers params
    (fun v => (BundleDirectory.sourceRows owner v.val).map
      (W.retainedBundle (copies:=copies) position origin code siteID edgeID ports channels groups slot base bank)) ordered

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentTaskPublishedRanks
section
/-! # Physical inverse descriptor ranks at the two task markers

The second sort writes a permutation of the descriptor rows. A task reads
the inverse permutation at its two raw marker ordinals, including for an
empty cell. The report tape can change the data in the receiving banks and
the number in the frame, while these inverse words lie in the earlier
geometry output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena.GeometryDirectories

/-- The ordinal and readback conditions for the two marker columns used by
the actual task builder. -/
structure MarkerBounds (g : GeometryDirectories) (cells : ℕ) (mem : ℕ → ℕ) : Prop where
  markers : cells ≤ g.stops ∧ g.stops+cells ≤ g.padded
  ranks : ∀ c < cells, mem (g.sorted+g.padded+c) < g.padded ∧
    mem (g.sorted+g.padded+(g.stops+c)) < g.padded

/-- Readback of just the inverse array transports the physical bounds.
The consuming bank may use a prefix of the geometry's cells. -/
theorem MarkerBounds.retained {g : GeometryDirectories} {cells count : ℕ} {src dst : ℕ → ℕ}
    (b : g.MarkerBounds cells src) (size : count ≤ cells)
    (keep : ∀ a, g.sorted+g.padded ≤ a → a < g.sorted+2*g.padded → dst a=src a) :
    g.MarkerBounds count dst := by
  obtain ⟨lo,hi⟩ := b.markers
  refine ⟨⟨by omega,by omega⟩,fun c hc => ?_⟩
  rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega)]
  exact b.ranks c (hc.trans_le size)

end RoutingISA.SignedTaskArena.GeometryDirectories

namespace CellPacketGeometry

open ParseBatchSort VPVNP.VerifierNetwork RoutingISA.SignedTaskArena
variable {σ E : Type} [Fintype σ] [Fintype E] {k w : ℕ}

namespace LiveWords

variable {s C q : ℕ} {I Orig : Type} [Fintype I]

/-- The canonical site-major template supplies the marker caps and both
inverse rank bounds of the published physical directory. -/
theorem Template.publishedTaskRanks (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H control preceding bundleBits : ℕ) (x : σ → Bool)
    (wide : 2^T.chunkDepth ≤ 2^w) (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total T.publicDepth T.chunkDepth), mem (dest+i.val) =
      value (fun j => (T.orderedFrame up anchors baseOwner pin pad dest H).eval x (.inl (i,j)))) :
    (GeometryDirectories.published dest T.publicDepth T.chunkDepth C T.chunkLabels.length
      control preceding bundleBits).MarkerBounds C mem := by
  obtain ⟨caps,ranks⟩ := T.descriptorMarkerRanks up anchors baseOwner pin pad dest H x wide mem output
  exact ⟨caps,ranks⟩

end LiveWords
end CellPacketGeometry

namespace DiagonalTallyCellReports

open RoutingISA RoutingISA.SignedTaskArena DiagonalTallyAllocation VPVNP.BurstRAM

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {l : ReportLayout}
    {cs : List (ReportCell l)} {q : ReportCursor}

/-- Every word in the inverse descriptor range below the receiving arena
survives the literal list of report writes. -/
theorem ReportAllocation.prepare_geometry_word (alloc : ReportAllocation pre post banks l cs q)
    (mem : ℕ → ℕ) (a : ℕ) (low : a < banks.bankStart) (frame : a ≠ l.frame+35) :
    applyWrites mem (prepareWrites cs q) a = mem a := by
  rw [←prepareWrites_image,Function.update_of_ne frame,cellWrites_image]
  exact writes_outside _ _ _ fun z hz => .inl (low.trans_le (alloc.aboveBankStart z hz))

/-- Every actual report return, with its own decoded tape and initial RAM,
keeps the two geometry marker bounds for all cells visited by the task builder. -/
theorem ReportAllocation.reportReturn_markerBounds {w description cells count : ℕ}
    {pub : Arg → Word w} {mem : Memory w} (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub mem cs q description) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (tape : ReportTape cs) (g : GeometryDirectories)
    (ranks : g.MarkerBounds cells (readings mem)) (size : count ≤ cells)
    (frame : l.frame+35 < g.sorted+g.padded) (below : g.sorted+2*g.padded ≤ banks.bankStart) :
    g.MarkerBounds count (readings (reportReturnEquiv seed mac s tape).val.2.2) := by
  have out := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [prepareWrites_image] at out
  apply ranks.retained size
  intro a lo hi
  rw [out]
  exact (alloc.tape _ _).prepare_geometry_word _ a (hi.trans_le below) (by omega)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeReportBindings
section
/-! # The native binding scan on arbitrary reports for the original retained sites

The scalar writer walks the immutable marked positions in stable source order. Its
private-use cursor starts after the supplied bank and the count digits and advances
by the actual expanded multiplicity of each source. Thus the native record stream
is the same ordered supplemental directory even on unsuccessful report guesses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse Packing.BottomReports

/-- The native writer at a single immutable source emits its original stage ties and
zero padding, using the public stride and the current private-use cursor. -/
theorem physicalBundle_rows (b : Bundle) (body : List Factor) (bank : ℕ → Bool) (q : LocalReportCursor)
    (stride : b.header.stride = bottomStride b.header.orig b.header.cap) :
    (physicalBundle b.header body b.factors bank).rows q =
      reportRows b.header.boxBase b.header.orig b.header.cap b.header.copies q.privateUse b.factors := by
  let f := b.header.writer q.packed q.privateUse q.supplement q.previousRows
  let native := physicalBundle b.header body b.factors bank
  change f.rows native.relative (positions b.header.orig b.factors).length ++
    [f.zeroRow (positions b.header.orig b.factors).length] = _
  rw [positions_length]
  apply writer_reportRows f b.factors native.relative stride
  intro i
  have hi : i.val < (positions b.header.orig b.factors).length := i.isLt
  simp only [ReportBundle.relative,native,physicalBundle,List.getElem?_eq_getElem hi,
    Option.map_some,Option.getD_some]
  rfl


/-- The native cell traversal uses exactly the cumulative marked-copy offsets of
the mathematical supplement for the listed sources, in their given order. -/
theorem bindingRows_physical {J : Type*} (origins : List J) (b : J → Bundle)
    (body : J → List Factor) (bank : J → ℕ → Bool) (q : LocalReportCursor)
    (stride : ∀ j ∈ origins, (b j).header.stride = bottomStride (b j).header.orig (b j).header.cap) :
    bindingRows (origins.map fun j => physicalBundle (b j).header (body j) (b j).factors (bank j)) q =
      supplements q.privateUse (origins.map b) := by
  induction origins generalizing q with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,bindingRows,supplements]
    rw [physicalBundle_rows _ _ _ q (stride j List.mem_cons_self),
      ih _ (fun u hu => stride u (.tail _ hu))]
    simp only [LocalReportCursor.advance,ReportBundle.useCount,physicalBundle,positions_length,Bundle.useBits]

/-- Count and use choices do not occur in the native strided binding records or
in the updates of the binding cursor. -/
theorem bindingRows_tapeBundles (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) (q : LocalReportCursor) :
    bindingRows (tapeBundles a p bs) q = bindingRows bs q := by
  induction bs generalizing p q with
  | nil => rfl
  | cons b bs ih =>
    simp only [tapeBundles,bindingRows,ih]
    rfl

/-- The individual assigned cell is the original owned cell with a slice of the
single finite native tape. Its slice starts after precisely the preceding cells. -/
private theorem tapeCells_get {l : ReportLayout} (a : ℕ → Bool) (p : ℕ) (cs : List (ReportCell l))
    (i : Fin cs.length) :
    (tapeCells a p cs)[i.val]'(by simp) =
      cs[i.val].withTape a (p+((cs.take i.val).map ReportCell.tailWidth).sum) := by
  induction cs generalizing p with
  | nil => exact i.elim0
  | cons c cs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [tapeCells]
    · simpa only [Fin.val_succ,tapeCells,List.getElem_cons_succ,List.take_succ_cons,
        List.map_cons,List.sum_cons,Nat.add_assoc] using ih (p+c.tailWidth) j

theorem ReportAssignments.length {l : ReportLayout} {cs : List (ReportCell l)} (rows : ReportAssignments cs) :
    rows.val.length = cs.length := by
  simpa only [eraseReportBits,tapeCells_length] using congrArg List.length rows.property

/-- The assigned row keeps every geometric field of the original. The reconstructed
tape contains its actual guessed bits, regardless of whether any checker accepts. -/
theorem ReportAssignments.row_eq {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (i : Fin cs.length) :
    let tape := (reportAssignmentEquiv cs).symm rows
    let a (k : ℕ) := if h : k < (reportBits cs).length then tape ⟨k,h⟩ else false
    rows.val[i.val]'(i.isLt.trans_eq rows.length.symm) =
      cs[i.val].withTape a ((cs.take i.val).map ReportCell.tailWidth).sum := by
  intro tape a
  have eq : cellsOfTape cs tape = rows.val :=
    congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have spec := tapeCells_get a 0 cs i
  simp only [Nat.zero_add] at spec
  change (cellsOfTape cs tape)[i.val]'_ = _ at spec
  simpa only [eq] using spec

/-- Arbitrary sampled counts and use bits on a genuine ordered input leave its
native binding stream at this row unchanged. -/
theorem assigned_bindingRows {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (i : Fin cs.length) (q : ReportCursor) :
    let r := rows.val[i.val]'(i.isLt.trans_eq rows.length.symm)
    bindingRows r.bundles (r.localStart q) = bindingRows cs[i.val].bundles (cs[i.val].localStart q) := by
  dsimp only
  rw [rows.row_eq i]
  apply bindingRows_tapeBundles

/-- The actual rows of any assigned cell are the original mathematical
supplement starting after its complete private bank, supply and gadget counts. -/
theorem assigned_physical_supplements {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (i : Fin cs.length) (q : ReportCursor)
    {J : Type*} (origins : List J) (b : J → Bundle) (body : J → List Factor) (bank : J → ℕ → Bool)
    (ordered : cs[i.val].bundles = origins.map fun j => physicalBundle (b j).header (body j) (b j).factors (bank j))
    (stride : ∀ j ∈ origins, (b j).header.stride = bottomStride (b j).header.orig (b j).header.cap) :
    let r := rows.val[i.val]'(i.isLt.trans_eq rows.length.symm)
    bindingRows r.bundles (r.localStart q) =
      supplements (cs[i.val].privateWires + cs[i.val].supplied + l.gadgets*l.countWidth) (origins.map b) := by
  intro r
  rw [assigned_bindingRows,ordered]
  exact bindingRows_physical origins b body bank _ stride

end DiagonalTallyCellReports

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports RoutingISA
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (layout : BundleDirectory.Layout) (control : CellControlRows.Layout) (l : ReportLayout)
    {leaves copies : ℕ} (wits : Fin leaves → WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (origin : Fin layout.bundles ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : ∀ i, ((wits i).routedFine position).Site ↪ Fin s)
    (edges : ∀ i, ((wits i).routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p)
    (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (slot base : Fin layout.bundles → ℕ)
    (bank : Fin layout.bundles → ℕ → Bool) (owner : Fin layout.bundles → Fin layout.cells)
    (mem : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)

local notation "source" => physicalReportRow (copies := copies) wits position origin code sites edges
  ports channels groups slot base bank
local notation "cs" => ReportDirectory.directoryCells layout control l owner source mem counts
local notation3 "original" => fun (j : Fin layout.bundles) => seedCoreBundle (wits (origin j).1) position code (sites _) (edges _)
  ports (origin j).2 (slot j) (base j) copies

/-- At an owned directory ordinal the native scan produces exactly the supplemental
records of the routed seed factors in that cell's stable source order. The private
and supplied widths come from the same live geometry columns as the received row.
This statement applies to the complete report-assignment fiber. -/
theorem assigned_seed_supplements (rows : ReportAssignments cs) (i : Fin (cs).length) (q₀ : ReportCursor) :
    let c := TypedTaskBuilder.globalCell control.toLayout mem i.val
    let r₀ := rows.val[i.val]'(i.isLt.trans_eq rows.length.symm)
    bindingRows r₀.bundles (r₀.localStart q₀) =
      supplements (mem (control.live+2*control.ports+c) + mem (control.offsets+2*control.cables+c) +
        l.gadgets*l.countWidth) ((BundleDirectory.sourceRows owner c).map original) := by
  intro c r₀
  let body (j : Fin layout.bundles) := (wits (origin j).1).seedStored position code (sites _) (edges _)
    ports channels groups (origin j).2
  have atCell : cs[i.val] = ReportDirectory.directoryCell layout control l owner source mem counts c := by
    simp only [ReportDirectory.directoryCells,List.getElem_ofFn,c]
  have native := assigned_physical_supplements rows i q₀ (BundleDirectory.sourceRows owner c) original body bank
    (by rw [atCell]; rfl) (fun _ _ => rfl)
  simpa only [atCell,ReportDirectory.directoryCell] using native

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeReportBindingReadback
section
/-! # Returned report words for the native supplemental cell splice

Each original bundle writes its binding record words at the advancing
supplement cursor. The complete traversal keeps them available, together
with their two counters and the same assignment's count and use bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation CellSparse CellSparse.Packet Packing.BottomReports
open private append_words from OAI.Fused.B0301x2
open private row_length from OAI.Fused.B0363x0

private theorem writer_length (f : Writer.Frame) (rel : ℕ → ℕ) (n : ℕ) : (f.rows rel n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Writer.Frame.rows,ih]

private theorem final_rows (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).previousRows = q.previousRows+(bindingRows bs q).length := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons,ih,bindingRows,List.length_append]
    simp only [LocalReportCursor.advance,ReportBundle.rows,List.length_append,List.length_singleton,writer_length]
    omega

/-- Contiguous readback across the separate native writes of the listed bundles. -/
private theorem bundle_words {l : ReportLayout} (bs : List ReportBundle) (q : LocalReportCursor)
    (mem : ℕ → ℕ) (resident : ∀ s ∈ bundleWrites l bs q, CellPacket.WordsAt mem s.address s.data) :
    CellPacket.WordsAt mem q.supplement ((bindingRows bs q).flatMap record) := by
  induction bs generalizing q with
  | nil => exact fun i => i.elim0
  | cons b bs ih =>
    rw [bindingRows,List.flatMap_append]
    have head := resident ⟨q.supplement,(b.rows q).flatMap record⟩ (by simp [bundleWrites,ReportBundle.writes])
    have rest := ih (q.advance b) (fun s hs => resident s (List.mem_append_right _ hs))
    apply append_words head
    simpa only [row_length,LocalReportCursor.advance,Nat.add_assoc] using rest

/-- At a given chronological ordinal the global cursors have traversed exactly the
preceding cells of this same assignment. -/
private theorem cell_writes_at {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (i : Fin cs.length) :
    let previous := (cs.take i.val).foldl (fun a c => c.after a) q
    ∀ s ∈ cs[i.val].writes previous, s ∈ cellWrites cs q := by
  induction cs generalizing q with
  | nil => exact i.elim0
  | cons c cs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact fun s hs => List.mem_append_left _ hs
    · intro previous s hs
      apply List.mem_append_right
      exact ih (c.after q) j s hs

/-- Values in the returned physical cell, with its actual record-list and word
counts, the complete list of encoded binding records, and the compact tail. -/
structure ReportCell.BindingReadback {l : ReportLayout} (r : ReportCell l) (q : ReportCursor)
    (mem : ℕ → ℕ) : Prop where
  recordCount : mem (l.counters+2*r.number) = (bindingRows r.bundles (r.localStart q)).length
  wordCount : mem (l.counters+2*r.number+1) = ((bindingRows r.bundles (r.localStart q)).flatMap record).length
  records : CellPacket.WordsAt mem (l.supplement+r.number*l.supplementStride)
    ((bindingRows r.bundles (r.localStart q)).flatMap record)
  width : mem (l.tailWidths+r.number) = r.tailWidth
  bits : CellPacket.WordsAt mem (r.external+r.supplied) (r.bits.map Bool.toNat)

private theorem ReportCell.bindingReadback {l : ReportLayout} (r : ReportCell l) (q : ReportCursor)
    (mem : ℕ → ℕ) (resident : ∀ s ∈ r.writes q, CellPacket.WordsAt mem s.address s.data) :
    r.BindingReadback q mem := by
  let start := r.localStart q
  let finish := r.localEnd q
  let addr := l.supplement+r.number*l.supplementStride
  have count : finish.previousRows = (bindingRows r.bundles start).length := by
    simpa only [finish,ReportCell.localEnd,start,ReportCell.localStart,Nat.zero_add] using
      final_rows r.bundles start
  have words : finish.supplement - addr = ((bindingRows r.bundles start).flatMap record).length := by
    have h := (bundle_fold_fields r.bundles start).2.2.2
    change finish.supplement=addr+supplementWords r.bundles at h
    rw [h,Nat.add_sub_cancel_left,binding_words,supplementWords]
  have size : finish.external-(r.external+r.supplied)=r.tailWidth := by
    rw [show finish.external=r.external+r.supplied+r.tailWidth from r.external_end q,Nat.add_sub_cancel_left]
  have counters := resident ⟨l.counters+2*r.number,[finish.previousRows,finish.supplement-addr]⟩ (by
    simp only [ReportCell.writes,List.mem_append,ReportCell.finalWrites,List.mem_cons]
    exact .inr (.inl rfl))
  have width := resident ⟨l.tailWidths+r.number,[finish.external-(r.external+r.supplied)]⟩ (by
    simp only [ReportCell.writes,List.mem_append,ReportCell.finalWrites,List.mem_cons]
    exact .inr (.inr (.inl rfl)))
  have bits := resident ⟨r.external+r.supplied,r.bits.map Bool.toNat⟩ (by simp [ReportCell.writes,ReportCell.finalWrites])
  refine ⟨?_,?_,?_,?_,bits⟩
  · simpa only [Nat.add_zero,List.getElem_cons_zero,count] using counters ⟨0,(by decide : 0<2)⟩
  · simpa only [List.getElem_cons_succ,List.getElem_cons_zero,words] using counters ⟨1,(by decide : 1<2)⟩
  · exact bundle_words r.bundles start mem (fun s hs => resident s
      (List.mem_append_left _ (List.mem_append_right _ hs)))
  · simpa only [Nat.add_zero,List.getElem_cons_zero,size] using width ⟨0,(by decide : 0<1)⟩

/-- The selected native report return provides all supplemental fields at the
physical global cell number, for every assignment on the actual received cells. -/
theorem assignedReportReturn_bindingReadback {w description : ℕ} {l : ReportLayout}
    {cs : List (ReportCell l)} {q : ReportCursor} {pub : Arg → Word w} {m : Memory w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    (alloc : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (rows : ReportAssignments cs) (i : Fin rows.val.length) :
    let mem := (assignedReportReturnEquiv seed mac s rows).val.2.2
    let previous := (rows.val.take i.val).foldl (fun a c => c.after a) q
    rows.val[i.val].BindingReadback previous (readings mem) := by
  intro mem previous
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape = rows.val :=
    congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have assigned : ReportAllocation pre post banks l (cellsOfTape cs tape) q := alloc.tape _ _
  rw [same] at assigned
  have image := (assignedReportReturnEquiv_spec seed mac s rows).2
  rw [prepareWrites_image] at image
  apply ReportCell.bindingReadback
  intro z hz
  change CellPacket.WordsAt (readings (assignedReportReturnEquiv seed mac s rows).val.2.2) _ _
  rw [image]
  exact writes_readback _ _ assigned.prepareWrites_pairwise _
    (List.mem_append_left _ (cell_writes_at rows.val q i z hz))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end
