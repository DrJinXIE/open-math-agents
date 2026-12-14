-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0226x0
import OAI.Fused.B0197x1
import Mathlib.Data.Sym.Sym2.Order
import OAI.Fused.B0211
import OAI.Fused.B0207x1
import OAI.Fused.B0028
import OAI.Fused.B0216
import OAI.Fused.B0135
import OAI.Fused.B0102x1

-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubeHostWeight
section
/-! # Scalar weight of a genuine assigned field packet plan

At each original site the table is read with the true private wire word and
the oriented public endpoint. Unused slots pin both independent ends to zero.
The remaining factors are the assigned scalar entries of the selected cubes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldPacketPlan

open Crossing Cube Cube.Physical Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical
open private scalarEval from OAI.Fused.B0226x0

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [CommRing F] (L : FieldPacketPlan N F)

/-- The scalar host table on the private wires and two independently opened
ends of each packet, with its actual slot padding tests. -/
noncomputable def scalarHost (T : N.Tables F) (x : Ports bits) (inside : ∀ c, N.InsideAssignment L.cell c)
    (single : SingleSlot L.dimension L.alphabet L.blocks (L.copies*L.bitWidth) → Bool)
    (ends : Packet L.dimension L.alphabet L.blocks → Ends L.dimension → Fin (L.copies*L.bitWidth) → Bool) : F :=
  if ∀ z ∉ Set.range L.slot, readEnd single ends false z = false ∧ readEnd single ends true z = false then
    ∏ c, ∏ v : {v : N.Site // L.cell v = c}, T v.val
      (fun i => siteWord N L.cell v.val i inside (fun dir j => readEnd single ends dir (L.slot j)))
      (fun p => x p.val)
  else 0

/-- The per-path weight computed by the actual plan factors into its scalar
host and exactly the individual entries of the selected cube tables. -/
theorem weight_eq_cubeTermWeight (T : N.Tables F) (x : Ports bits) (a : L.Path) :
    L.weight T x a = cubeTermWeight L.table (L.scalarHost T x a.1) a.2 := by
  simp only [weight, pathTag, globalEntry, scalarEval, cubeTermWeight, map_mul, map_prod,
    assignmentEntry, Network.read, packetTables, interpret_gadget, id_eq, eval_C]
  congr 1
  unfold host scalarHost
  split <;> simp only [cellTag, scalarTags, map_prod, interpret_gadget, id_eq, eval_C, map_zero]

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupChargeBounds
section
/-! # Total and per-group communication costs of the physical schedule

The two groups incident to a shared list each pay its full length. The incoming
data use the balanced-label counts. The original padded wires can contribute
to at most two groups.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Finset VPVNP VPVNP.MotifBase

variable {n d blocks K h : ℕ}

private theorem sum_sorted (v : Sym2 (Fin d) → ℕ) :
    (∑ s : Fin d, ∑ t : Fin d, if s ≤ t then v (Sym2.mk s t) else 0) = ∑ r, v r := by
  let sorted := fun p : Fin d × Fin d => p.1 ≤ p.2
  let value := fun p : Fin d × Fin d => v (Sym2.mk p.1 p.2)
  rw [← Fintype.sum_prod_type (fun p : Fin d × Fin d => if sorted p then value p else 0)]
  rw [← sum_filter, sum_subtype (p := sorted) (univ.filter sorted) (fun _ => by simp) value]
  exact Fintype.sum_equiv Sym2.sortEquiv.symm _ v fun _ => rfl

/-- Each reserved shared list is charged to its two distinct endpoint groups. -/
theorem sum_incidentWidth (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) :
    (∑ u, incidentWidth blocks K h D u) =
      2*(cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n d blocks)*MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h) := by
  let v (r : Sym2 (Fin d)) := D.2 r D.1 + rowSelectorBits n d blocks K h D.1 r
  let part (u t : Fin d) := if u ≤ t then v (Sym2.mk u t) else 0
  have split (u t : Fin d) : (if u = t then 0 else v (Sym2.mk u t)) = part u t + part t u := by
    rcases lt_trichotomy u t with hlt | rfl | hgt
    · simp [part,hlt.le,hlt.not_ge,hlt.ne]
    · have diag : (Sym2.mk u u).IsDiag := Sym2.mk_isDiag_iff.mpr rfl
      have hv : v (Sym2.mk u u) = 0 := by
        dsimp only [v]
        rw [hp.1,diagonal_row_width b s select D.1 _ diag,
          diagonal_row_selectors n d blocks K h D.1 _ diag,Nat.zero_add]
      simp [part,hv]
    · simp [part,hgt.le,hgt.not_ge,hgt.ne',show Sym2.mk t u = Sym2.mk u t from Sym2.eq_swap]
  have eq : (∑ u, ∑ t, part u t) = ∑ r, v r := sum_sorted v
  change (∑ u : Fin d, ∑ t, if u = t then 0 else v (Sym2.mk u t)) = _
  simp_rw [split, sum_add_distrib]
  rw [sum_comm (f := fun u t => part t u),eq,← two_mul]
  exact congrArg (2*·) (reserved_sum b s select D hp)

private theorem row_fiber_le {T : Type*} [Fintype T] (s : Fin d)
    (row : T → Sym2 (Fin d)) (w : T → ℕ) :
    (∑ t, ∑ a, if row a = Sym2.mk s t then w a else 0) ≤
      ∑ a, if s ∈ row a then w a else 0 := by
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  by_cases found : ∃ t, row a = Sym2.mk s t
  · obtain ⟨u,hu⟩ := found
    have eq (t : Fin d) : Sym2.mk s u = Sym2.mk s t ↔ u = t :=
      (Sym2.mkEmbedding s).injective.eq_iff
    simp [hu,eq]
  · have miss (t : Fin d) : row a ≠ Sym2.mk s t := fun h => found ⟨t,h⟩
    simp [miss]

/-- The fixed packet format bounds the incident lists of each group by its raw
load times the largest local expansion factor. Singletons require one bit. -/
theorem incidentWidth_le_raw (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (pass : passesLengths b s select D) (u : Fin d)
    (M : ℕ) (hM : 1 ≤ M)
    (packet : h*s + MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h ≤ M*(2^n*(h*b))) :
    incidentWidth blocks K h D u ≤ M * groupRaw (blocks*(h*b)) D.1 u := by
  let sel := MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h
  let pr := fun p : Packet n d blocks => itemRow D.1 (.inl p : Item n d blocks (h*b))
  let sr := fun z : SingleSlot n d blocks (h*b) => itemRow D.1 (.inr z)
  let pw := fun p : Packet n d blocks => crossCount b s select (.inl p) D.1 + sel
  let sw := fun z : SingleSlot n d blocks (h*b) => crossCount b s select (.inr z) D.1
  have row (r : Sym2 (Fin d)) : D.2 r D.1 + rowSelectorBits n d blocks K h D.1 r =
      (∑ p, if pr p = r then pw p else 0) + (∑ z, if sr z = r then sw z else 0) := by
    rw [pass.1,subtotals,Fintype.sum_sum_type,rowSelectorBits,add_right_comm]
    apply congrArg (· + ∑ z, if sr z = r then sw z else 0)
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hrow : pr p = r
    · change (if pr p = r then _ else 0) + (if pr p = r then _ else 0) = _
      simp [hrow,pw,sel]
    · change (if pr p = r then _ else 0) + (if pr p = r then _ else 0) = _
      simp [hrow]
  have packetBound (p : Packet n d blocks) : pw p ≤ M*(2^n*(h*b)) := by
    have bound : crossCount b s select (.inl p) D.1 ≤ h*s := by
      rw [packet_crossCount]
      calc
        _ ≤ ∑ e, payload (onEdge s) (select p).2 e :=
          sum_le_sum fun _ _ => by split <;> omega
        _ = h*s := by unfold payload; rw [sum_comm]; simp [onEdge]
    exact (Nat.add_le_add_right bound sel).trans packet
  have singleBound (z : SingleSlot n d blocks (h*b)) : sw z ≤ M := (Bool.toNat_le _).trans hM
  calc
    incidentWidth blocks K h D u ≤ ∑ t, ((∑ p, if pr p = Sym2.mk u t then pw p else 0) +
        ∑ z, if sr z = Sym2.mk u t then sw z else 0) := by
      apply sum_le_sum
      intro t _
      by_cases hut : u = t
      · rw [ite_eq_left hut]; exact Nat.zero_le _
      · rw [ite_eq_right hut,row]
    _ ≤ (∑ p, if u ∈ pr p then pw p else 0) + (∑ z, if u ∈ sr z then sw z else 0) := by
      rw [sum_add_distrib]
      exact Nat.add_le_add (row_fiber_le u pr pw) (row_fiber_le u sr sw)
    _ ≤ M*((∑ p, if u ∈ pr p then 2^n*(h*b) else 0) + (∑ z, if u ∈ sr z then 1 else 0)) := by
      rw [Nat.mul_add,Finset.mul_sum,Finset.mul_sum]
      apply Nat.add_le_add
      · apply sum_le_sum
        intro p _
        by_cases hu : u ∈ pr p <;> simp [hu,packetBound]
      · apply sum_le_sum
        intro z _
        by_cases hu : u ∈ sr z <;> simp [hu,singleBound]
    _ = _ := congrArg (M*·) (item_raw_eq_groupRaw D.1 u)

variable {Cell A : Type*} [Fintype A]

/-- Each incoming datum is charged once, to its own receiving group. -/
theorem sum_incomingWidth (label : Cell → Label (n+1) d) (recv : A → Cell)
    (w : A → ℕ) (i : Fin (n+1)) : (∑ s, incomingWidth label recv w i s) = ∑ a, w a := by
  unfold incomingWidth
  rw [sum_comm]
  simp

/-- Balancing each complete label bounds all data in a symbol group by `4W/d`. -/
theorem incomingWidth_le [Fintype Cell] [DecidableEq Cell] (label : Cell → Label (n+1) d) (recv : A → Cell)
    (w : A → ℕ) (i : Fin (n+1)) (s : Fin d) (W : ℝ)
    (balanced : ∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits w => recv b.1) u) label ≤
      4*W/(d^(n+1) : ℕ)) : (incomingWidth label recv w i s : ℝ) ≤ 4*W/d := by
  let labels := univ.filter fun u : Label (n+1) d => u i = s
  let bits := fun u : Label (n+1) d =>
    Balancing.load (Balancing.datum (fun b : Balancing.Bits w => recv b.1) u) label
  have bits_eq u : bits u = ∑ a, if label (recv a) = u then (w a : ℝ) else 0 :=
    datum_load_eq_widths label recv w u
  have eq : (incomingWidth label recv w i s : ℝ) = ∑ u ∈ labels, bits u := by
    simp only [bits_eq,incomingWidth,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    by_cases h : label (recv a) i = s <;> simp [labels,h]
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt s.isLt
  calc
    _ = ∑ u ∈ labels, bits u := eq
    _ ≤ ∑ _u ∈ labels, 4*W/(d^(n+1) : ℕ) := sum_le_sum fun u _ => balanced u
    _ = 4*W/d := by
      have card : labels.card = d^n := card_fixed_symbol i s
      simp only [sum_const,nsmul_eq_mul,card,Nat.cast_pow,pow_succ]
      field_simp
      push_cast
      ring

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRouteGeometry
section
/-! # Physical preparation of each virtual sorting site's public data

The site index is a tagged fixed-width binary word in the saved literal. Its actual bit
length supplies the address-width tally. The original public word and bucket supply the
other tallies. The real block copies the closed record array; the virtual padding block
uses the same number of zero bits. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape

/-- The public metadata remainder saved by the input parser. -/
abbrev metadata : Port := .entry (.inl (.peek .input))
/-- Original public capacity in unary, retained through all record emissions. -/
abbrev bucket : Port := .entry (.inr .bucket)
/-- The sorted input is formed only after all initialization and instruction records have
been appended and the buffer closed. -/
abbrev closedBlock : Port := .entry (.inr (.emit (.buffer .output)))

private abbrev tmp := Port.work .tmp

private def taggedPorts (lane : Bool) : Option Unit → Port
  | none => metadata
  | some _ => .post lane SitePost.addressPort

private theorem tagged_inj (lane : Bool) : Function.Injective (taggedPorts lane) := by
  rintro (_ | ⟨⟩) (_ | ⟨⟩) h <;> simp_all [taggedPorts]

private def readId (lane : Bool) : FiniteRoutine Port :=
  (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).onPorts (taggedPorts lane)

private theorem readId_runs (lane : Bool) (s : Stacks Port) (bs rest : List Bool)
    (hi : s metadata = Evaluator.InputBank.fieldBits bs ++ rest)
    (hz : s (.post lane SitePost.addressPort) = []) :
    (readId lane).Runs (3*bs.length+1) s
      (Function.update (Function.update s metadata rest) (.post lane SitePost.addressPort) bs) := by
  apply (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).runs_onPorts_framed (tagged_inj lane)
    (Evaluator.InputBank.readField_runs () bs rest (fun _ => []))
  · rintro (_ | ⟨⟩) <;> assumption
  · rintro (_ | ⟨⟩) <;> simp [taggedPorts, Evaluator.InputBank.frame]
  · intro p hp
    have h₁ : p ≠ metadata := fun e => hp none e.symm
    have h₂ : p ≠ .post lane SitePost.addressPort := fun e => hp (some ()) e.symm
    simp [h₁,h₂]

private def marks (src dst : Port) : ℕ → FiniteRoutine Port
  | 0 => .ret
  | k+1 => (WordCopy.mapWord tmp dst (fun _ => true) src).followedBy (marks src dst k)

private theorem marks_run (src dst : Port) (k : ℕ) (s : Stacks Port) (hne : src ≠ dst)
    (h₁ : src ≠ tmp) (h₂ : tmp ≠ dst) (ht : s tmp = []) :
    (marks src dst k).Runs (k*(5*(s src).length+2)+1) s
      (Function.update s dst (List.replicate (k*(s src).length) true ++ s dst)) := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,List.replicate_zero,List.nil_append,Function.update_eq_self]
    exact Routine.runs_ret s
  | succ k ih =>
    let L := (s src).length
    let mid := Function.update s dst (List.replicate L true ++ s dst)
    have run := WordCopy.mapWord_run tmp dst (fun _ => true) h₁ hne h₂ s ht
    simp only [List.map_const',List.reverse_replicate] at run
    have rest := ih mid (by simpa [mid,Function.update_of_ne h₂] using ht)
    have hsrc : mid src = s src := Function.update_of_ne hne ..
    rw [hsrc] at rest
    change (marks src dst (k+1)).Runs ((k+1)*(5*L+2)+1) s
      (Function.update s dst (List.replicate ((k+1)*L) true ++ s dst))
    rw [show (k+1)*(5*L+2)+1 = (5*L+2)+(k*(5*L+2)+1) by ring,Nat.succ_mul k L,List.replicate_add]
    simpa only [marks,mid,Function.update_self,Function.update_idem,List.append_assoc] using run.followedBy rest

private def block (lane : Bool) : FiniteRoutine Port :=
  if lane then WordCopy.mapWord tmp (.post lane SitePost.blockPort) (fun _ => false) closedBlock
  else SuccessorFields.prependCopy closedBlock (.post lane SitePost.blockPort) tmp

/-- Canonical bytes of the real or padded virtual array. -/
def blockContents (lane : Bool) (real : List Bool) : List Bool :=
  if lane then List.replicate real.length false else real

private theorem block_run (lane : Bool) (s : Stacks Port) (ht : s tmp = [])
    (hb : s (.post lane SitePost.blockPort) = []) :
    (block lane).Runs (5*(s closedBlock).length+2) s
      (Function.update s (.post lane SitePost.blockPort) (blockContents lane (s closedBlock))) := by
  cases lane
  · simpa only [block,blockContents,Bool.false_eq_true,ite_false,hb,List.append_nil] using
      SuccessorFields.prependCopy_runs closedBlock (.post false SitePost.blockPort) tmp
        (by decide) (by decide) (by decide) s ht
  · exact WordCopy.zero_template tmp (.post true SitePost.blockPort) (by decide : closedBlock ≠ tmp)
      (by decide) (by decide) s ht hb

/-- A fixed virtual-site setup, starting at the tagged index. All sizes are read from
actual stack lengths rather than embedded in the finite control. -/
def geometry (lane : Bool) : FiniteRoutine Port :=
  ((((readId lane).followedBy (marks widthSource (.post lane SitePost.widthPort) 1)).followedBy
    (marks (.post lane SitePost.addressPort) (.post lane SitePost.addressWidthPort) 1)).followedBy
      (marks bucket (.post lane SitePost.slotsPort) 4)).followedBy (block lane)

/-- Exact time of the public setup and record-block staging. -/
def geometryTime (d w H bytes : ℕ) := 8*d + 5*w + 20*H + 5*bytes + 18

/-- Bank after staging the index, geometry tallies and real or empty physical record block. -/
def installed {d : ℕ} (lane : Bool) (w H : ℕ) (v : Word d) (rest : List Bool) (s : Stacks Port) :
    Stacks Port :=
  let a := Function.update (Function.update s metadata rest) (.post lane SitePost.addressPort) (wordBits v)
  let b := Function.update a (.post lane SitePost.widthPort) (List.replicate w true)
  let c := Function.update b (.post lane SitePost.addressWidthPort) (List.replicate d true)
  let f := Function.update c (.post lane SitePost.slotsPort) (List.replicate (4*H) true)
  Function.update f (.post lane SitePost.blockPort) (blockContents lane (s closedBlock))

/-- All of the sorter's initially vacant stacks are actually prepared from the parsed
public fields and the emitted physical block. -/
theorem geometry_runs {d : ℕ} (lane : Bool) (w H : ℕ) (v : Word d) (s : Stacks Port)
    (rest : List Bool) (hi : s metadata = Evaluator.InputBank.fieldBits (wordBits v) ++ rest)
    (hw : (s widthSource).length = w) (hH : (s bucket).length = H) (ht : s tmp = [])
    (hz : ∀ p, s (.post lane p) = []) :
    (geometry lane).Runs (geometryTime d w H (s closedBlock).length) s (installed lane w H v rest s) := by
  let addr := Port.post lane SitePost.addressPort
  let wid := Port.post lane SitePost.widthPort
  let dw := Port.post lane SitePost.addressWidthPort
  let slots := Port.post lane SitePost.slotsPort
  let x := Function.update (Function.update s metadata rest) addr (wordBits v)
  let y := Function.update x wid (List.replicate w true)
  let z := Function.update y dw (List.replicate d true)
  let u := Function.update z slots (List.replicate (4*H) true)
  have idRun := readId_runs lane s (wordBits v) rest hi (hz _)
  rw [length_wordBits] at idRun
  have widthRun := marks_run widthSource wid 1 x (by simp [wid]) (by decide) (by simp [wid]) (by simpa [x,addr] using ht)
  have adrRun := marks_run addr dw 1 y (by simp [addr,dw,SitePost.addressPort,SitePost.addressWidthPort])
    (by simp [addr]) (by simp [dw]) (by simpa [y,x,wid,addr] using ht)
  have slotRun := marks_run bucket slots 4 z (by simp [slots]) (by decide) (by simp [slots])
    (by simpa [z,y,x,wid,dw,addr] using ht)
  have blockRun := block_run lane u (by simpa [u,z,y,x,slots,dw,wid,addr] using ht)
    (by cases lane <;> exact hz _)
  have wx : x widthSource = s widthSource := rfl
  have wy : x wid = [] := by cases lane <;> exact hz _
  have ay : y addr = wordBits v := by cases lane <;> rfl
  have dy : y dw = [] := by cases lane <;> exact hz _
  have bz : z bucket = s bucket := rfl
  have sz : z slots = [] := by cases lane <;> exact hz _
  have bu : u closedBlock = s closedBlock := rfl
  rw [wx,hw,wy,one_mul,List.append_nil,one_mul] at widthRun
  rw [ay,length_wordBits,dy,one_mul,List.append_nil,one_mul] at adrRun
  rw [bz,hH,sz,List.append_nil] at slotRun
  rw [bu] at blockRun
  have total := (((idRun.followedBy widthRun).followedBy adrRun).followedBy slotRun).followedBy blockRun
  convert total using 1 <;> first | rfl | (unfold geometryTime; omega)

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRouteSite
section
/-! # A fully populated physical team sorting bank from the two retained bit streams

The public literal supplies the virtual identifier; the interior stream supplies the links.
The record array is the actual closed buffer on the real block and the all-empty encoding
on a padding block. The resulting bank is exactly the one on which the sorter's time and
count theorems apply.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization RAMBoundary TeamTapeSorting
open RAMTape.Boundary (recordBytes blockBytes)

variable {d e w : ℕ}

/-- Bank of public sorter geometry immediately before the message fields are routed. -/
theorem installed_raw (lane : Bool) (H w : ℕ) (v : Word d) (tail : List Bool) (s : Stacks Port)
    (hz : ∀ i, s (.post lane i) = []) :
    installed lane w H v tail s ∘ Port.post lane =
      SitePost.rawBank d w (4*H) (wordBits v) (blockContents lane (s closedBlock)) [] [] [] [] := by
  funext i
  rcases i with (c | (((r|z)|o)|u)) | extra <;> cases lane <;>
    first | (cases c <;> first | rfl | exact hz _) | (cases r <;> first | rfl | exact hz _) |
      (cases z <;> first | rfl | exact hz _) | (cases o <;> first | rfl | exact hz _) |
      (cases u <;> rfl) | (cases extra <;> first | rfl | exact hz _)

/-- Stage one virtual bank, reading its index from the literal and its link bytes from
the interior tape. This is a single physical table shared by all widths and indices. -/
def site (lane : Bool) : FiniteRoutine Port := (geometry lane).followedBy (row lane)

/-- Physical poststate of one complete bank loader. -/
def siteOutput (lane : Bool) (a : Fields d e w) (v : Word d) (tail rest : List Bool)
    (s : Stacks Port) : Stacks Port :=
  routed lane a v rest (installed lane w (2^e) v tail s)

/-- Both input pointers advance and no other public geometry or scratch changes. -/
theorem siteOutput_frame (lane : Bool) (a : Fields d e w) (v : Word d) (tail rest : List Bool)
    (s : Stacks Port) :
    let t := siteOutput lane a v tail rest s
    t metadata = tail ∧ t source = rest ∧ t widthSource = s widthSource ∧ t bucket = s bucket ∧
      t .suffixSize = s .suffixSize ∧ t closedBlock = s closedBlock ∧
      (∀ p, t (.work p) = s (.work p)) ∧ ∀ p, t (.post (!lane) p) = s (.post (!lane) p) := by
  intro t
  have hx := routed_frame lane a v rest (installed lane w (2^e) v tail s)
  refine ⟨?_,hx.1,hx.2.1,?_,hx.2.2.1,?_,fun p => hx.2.2.2 p,?_⟩
  · exact (routed_other lane a v rest _ _ (by decide) (by simp) (by simp) (by simp)).trans
      (by simp [installed])
  · exact routed_other lane a v rest _ _ (by decide) (by simp) (by simp) (by simp)
  · exact routed_other lane a v rest _ _ (by decide) (by simp) (by simp) (by simp)
  · intro p
    have h := routed_other lane a v rest (installed lane w (2^e) v tail s) (.post (!lane) p)
      (by simp) (by cases lane <;> simp) (by cases lane <;> simp) (by cases lane <;> simp)
    exact h.trans (by cases lane <;> simp [installed])

/-- Complete deterministic virtual-site loading, with the literal and interior inputs
still containing all their unused suffixes. -/
theorem site_runs (lane : Bool) (a : Fields d e w) (v : Word d) (s : Stacks Port) (tail rest : List Bool)
    (hid : s metadata = Evaluator.InputBank.fieldBits (wordBits v) ++ tail)
    (hin : s source = rowBits a v ++ rest) (hw : (s widthSource).length = w)
    (hH : (s bucket).length = 2^e) (hc : (s .suffixSize).length = comparisonSize d e w)
    (hcount : s (.work .count) = []) (ht : s (.work .tmp) = []) (hz : ∀ i, s (.post lane i) = []) :
    (site lane).Runs (geometryTime d w (2^e) (s closedBlock).length + rowTime w (comparisonSize d e w))
      s (siteOutput lane a v tail rest s) := by
  have geom := geometry_runs lane w (2^e) v s tail hid hw hH ht hz
  have links := row_runs lane a v (installed lane w (2^e) v tail s) rest hin hw hc hcount ht
  exact geom.followedBy links

/-- The two raw routed endpoint words and the complete padded block occupy the very ports
used by the original physical post-pass theorem. -/
theorem siteOutput_raw (lane : Bool) (a : Fields d e w) (v : Word d) (s : Stacks Port)
    (tail rest : List Bool) (hz : ∀ i, s (.post lane i) = []) :
    siteOutput lane a v tail rest s ∘ Port.post lane = SitePost.rawBank d w (4*2^e)
      (wordBits v) (blockContents lane (s closedBlock)) (comparisonBits a v) []
      (recordBytes (incoming a v)) (recordBytes (outgoing a v)) :=
  routed_post_bank lane a v rest _ _ _ _ _ (installed_raw lane (2^e) w v tail s hz)

private theorem vacant_bytes (hw : 2 ≤ w) :
    blockBytes (List.ofFn (SortReplay.emittedBlock hw e [])) =
      List.replicate (blockBits (2^e) w) false := by
  rw [SortReplay.emittedBlock_bytes]
  apply List.ext_getElem
  · simp [blockBits]
  · intro i hi hj
    rw [List.getElem_ofFn, List.getElem_replicate]
    obtain ⟨⟨j,t⟩,he⟩ := finProdFinEquiv.surjective (⟨i,by simpa using hi⟩ : Fin ((4*2^e*5)*w))
    rw [← he, Format.encode, arrayBits_at]
    change RAMSerialization.wordBits w (0 : Word w) t = false
    exact wordBits_zero t

/-- The primary bank carries the physically closed input records. The padded virtual bank
contains canonical empty slots even when the primary block has nonzero records. -/
theorem siteOutput_prestate (hw : 2 ≤ w) (lane : Bool) (a : Fields d e w) (v : Word d)
    (s : Stacks Port) (tail rest : List Bool) (rs : List (WordRecord w))
    (hb : s closedBlock = List.ofFn ((blockFormat (2^e) hw).encode (RecordBuffer.slots (2^e) rs)))
    (hz : ∀ i, s (.post lane i) = []) :
    siteOutput lane a v tail rest s ∘ Port.post lane =
      SitePost.prestate v (incoming a v) (outgoing a v)
        (SortReplay.emittedBlock hw e (if lane then [] else rs), []) (comparisonBits a v) := by
  rw [siteOutput_raw _ _ _ _ _ _ hz, SitePost.prestate_eq_raw]
  refine congrArg₂ (fun slots bytes => SitePost.rawBank d w slots (wordBits v) bytes (comparisonBits a v) []
    (recordBytes (incoming a v)) (recordBytes (outgoing a v))) (record_width e).symm ?_
  cases lane with
  | false => simp [blockContents,hb,SortReplay.emittedBlock_bytes]
  | true => simp [blockContents,hb,vacant_bytes,blockBits]

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRouteDispatch
section
/-! # Dispatching one or two virtual sorter banks from pinned geometry bits

The routing program always prepares its primary bank. It reads the physical presence bit
in the literal and retains it for the subsequent verifier. Only a true bit stages the
second bank, using the following tagged virtual index and the next interior link segment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape TeamTapeSorting RAMSerialization

variable {d e w : ℕ}

/-- The remembered presence bit for the second virtual site. -/
abbrev secondFlag : Port := .work .size

/-- Optional secondary index field, with a physical presence bit at its head. -/
def secondId (v : Option (Word d)) : List Bool :=
  match v with
  | none => [false]
  | some u => true :: Evaluator.InputBank.fieldBits (wordBits u)

/-- The public metadata consumed by all router setup phases. -/
def metadataBits (n e w : ℕ) (v : Word d) (other : Option (Word d)) : List Bool :=
  sizeBits n d e w ++ (Evaluator.InputBank.fieldBits (wordBits v) ++ secondId other)

/-- Real-owner link bits. Absence of a second virtual block consumes no payload. -/
def ownerBits (a : Fields d e w) (v : Word d) (other : Option (Word d)) : List Bool :=
  rowBits a v ++ (other.elim [] (rowBits a))

private def flag (b : Bool) : FiniteRoutine Port := .ofRoutine (Routine.push secondFlag b)

private def optionalSite : FiniteRoutine Port := .ofRoutine (Routine.popCase metadata
  (Routine.halt false) (flag false).body ((flag true).followedBy (site true)).body)

/-- The fixed one/two-site dispatcher after reading the common suffix size. -/
def dispatch : FiniteRoutine Port := (site false).followedBy optionalSite

/-- The entire fixed loader from binary geometry and raw incident link streams. -/
def loader : FiniteRoutine Port := readSize.followedBy dispatch

/-- Record the optional-site bit and advance the public literal pointer past it. -/
def marked (s : Stacks Port) (b : Bool) (tail : List Bool) : Stacks Port :=
  Function.update (Function.update s metadata tail) secondFlag (b :: s secondFlag)

/-- Result after staging all real-owner virtual blocks. The saved presence bit chooses
exactly the same validation banks later. -/
def ownerOutput (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (tail rest : List Bool) (s : Stacks Port) : Stacks Port :=
  match other with
  | none => marked (siteOutput false a v (false::tail) rest s) false tail
  | some u =>
    let first := siteOutput false a v (true :: (Evaluator.InputBank.fieldBits (wordBits u) ++ tail))
      (rowBits a u ++ rest) s
    siteOutput true a u tail rest (marked first true (Evaluator.InputBank.fieldBits (wordBits u) ++ tail))

/-- One virtual block's total setup time, including arbitrary bytes in the closed array. -/
def siteTime (d e w bytes : ℕ) := geometryTime d w (2^e) bytes + rowTime w (comparisonSize d e w)

/-- Number of virtual banks physically served by an owner. -/
def lanes (other : Option (Word d)) : ℕ := if other.isSome then 2 else 1

/-- The dispatcher reads the real public bit at the current metadata position. Primary
and secondary fields are consumed in order, with exactly two instructions for the branch
and the retained flag bit. -/
theorem dispatch_runs (a : Fields d e w) (v : Word d) (other : Option (Word d)) (s : Stacks Port)
    (tail rest : List Bool)
    (hi : s metadata = Evaluator.InputBank.fieldBits (wordBits v) ++ (secondId other ++ tail))
    (hs : s source = ownerBits a v other ++ rest) (hw : (s widthSource).length = w)
    (hH : (s bucket).length = 2^e) (hc : (s .suffixSize).length = comparisonSize d e w)
    (hm : s (.work .count) = []) (ht : s (.work .tmp) = []) (hz : ∀ b i, s (.post b i) = []) :
    dispatch.Runs (lanes other * siteTime d e w (s closedBlock).length + 2) s
      (ownerOutput a v other tail rest s) := by
  cases other with
  | none =>
    let f := siteOutput false a v (false :: tail) rest s
    have rf := site_runs false a v s (false :: tail) rest (by simpa [secondId] using hi)
      (by simpa [ownerBits] using hs) hw hH hc hm ht (hz false)
    have hmeta := (siteOutput_frame false a v (false::tail) rest s).1
    have put : (flag false).Runs 1 (Function.update f metadata tail) (marked f false tail) :=
      Routine.runs_push secondFlag false _
    have ro := Routine.runs_popCase_false metadata (Routine.halt false) (flag false).body
      ((flag true).followedBy (site true)).body hmeta put
    simpa only [dispatch, lanes, Option.isSome_none, Bool.false_eq_true, ite_false, one_mul, siteTime,
      ownerOutput, optionalSite, f] using rf.followedBy (show optionalSite.Runs 2 f (marked f false tail) from ro)
  | some u =>
    let publicTail := Evaluator.InputBank.fieldBits (wordBits u) ++ tail
    let f := siteOutput false a v (true :: publicTail) (rowBits a u ++ rest) s
    let mid := marked f true publicTail
    have rf := site_runs false a v s (true :: publicTail) (rowBits a u ++ rest)
      (by simpa [secondId,publicTail] using hi) (by simpa [ownerBits,List.append_assoc] using hs)
      hw hH hc hm ht (hz false)
    obtain ⟨hmeta,hsrc,hwidth,hbucket,hsize,hblock,hwork,hpost⟩ :=
      siteOutput_frame false a v (true :: publicTail) (rowBits a u ++ rest) s
    have put : (flag true).Runs 1 (Function.update f metadata publicTail) mid :=
      Routine.runs_push secondFlag true _
    have second := site_runs true a u mid tail rest (by simp [mid,marked,publicTail]) hsrc
      ((congrArg List.length hwidth).trans hw) ((congrArg List.length hbucket).trans hH)
      ((congrArg List.length hsize).trans hc) ((hwork .count).trans hm) ((hwork .tmp).trans ht)
      (fun i => (hpost i).trans (hz true i))
    have hb : mid closedBlock = s closedBlock := hblock
    rw [hb] at second
    have branch := Routine.runs_popCase_true metadata (Routine.halt false) (flag false).body
      ((flag true).followedBy (site true)).body hmeta (put.followedBy second)
    have together := rf.followedBy (show optionalSite.Runs _ f _ from branch)
    let D := siteTime d e w (s closedBlock).length
    change dispatch.Runs (2*D+2) s (siteOutput true a u tail rest mid)
    rw [show 2*D+2 = D+(1+D+1) by omega]
    exact together

/-- Bank with the consumed size field and its decoded tally. -/
def sized (s : Stacks Port) (L : ℕ) (tail : List Bool) : Stacks Port :=
  Function.update (Function.update s metadata tail) .suffixSize (List.replicate L true)

/-- Complete execution from the compact metadata and actual interior links, before the
sorter verifies the independently assigned records and messages. -/
theorem loader_runs (n : ℕ) (a : Fields d e w) (v : Word d) (other : Option (Word d)) (s : Stacks Port)
    (tail rest : List Bool) (fit : comparisonSize d e w ≤ n)
    (hi : s metadata = metadataBits n e w v other ++ tail) (hs : s source = ownerBits a v other ++ rest)
    (hw : (s widthSource).length = w) (hH : (s bucket).length = 2^e) (hc : s .suffixSize = [])
    (hb : s (.entry (.inl .bits)) = []) (hh : s (.entry (.inl .high)) = [])
    (htmp : s (.entry (.inl .scratch)) = []) (hm : s (.work .count) = [])
    (ht : s (.work .tmp) = []) (hz : ∀ b i, s (.post b i) = []) :
    let suffix := Evaluator.InputBank.fieldBits (wordBits v) ++ (secondId other ++ tail)
    let mid := sized s (comparisonSize d e w) suffix
    ∃ t ≤ 7*comparisonSize d e w + 9*Nat.clog 2 (n+1)+3 +
      (lanes other * siteTime d e w (s closedBlock).length + 2),
      loader.Runs t s (ownerOutput a v other tail rest mid) := by
  intro suffix mid
  obtain ⟨t,htime,parsed⟩ := readSize_runs n d e w fit s suffix
    (by simpa [suffix,metadataBits,List.append_assoc] using hi) hb hh htmp hc
  have raw := dispatch_runs a v other mid tail rest (by simp [mid,sized,suffix]) hs hw hH
    (by simp [mid,sized]) hm ht (fun b i => by simpa [mid,sized] using hz b i)
  exact ⟨_,Nat.add_le_add_right htime _,parsed.followedBy raw⟩

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRouteVerified
section
/-! # Final owner banks and all-branch clock of the physical team router -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization TeamTapeSorting

variable {d e w : ℕ}

/-- Both input suffixes are retained verbatim, and the verdict wrapper can read the actual
choice of virtual banks on its saved flag stack. -/
theorem ownerOutput_frame (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (tail rest : List Bool) (s : Stacks Port) :
    let out := ownerOutput a v other tail rest s
    out metadata = tail ∧ out source = rest ∧ out secondFlag = other.isSome :: s secondFlag := by
  intro out
  cases other with
  | none =>
    let f := siteOutput false a v (false::tail) rest s
    have hf := siteOutput_frame false a v (false::tail) rest s
    exact ⟨by simp [out,ownerOutput,marked],hf.2.1,by
      change marked f false tail secondFlag = false :: s secondFlag
      simp only [marked,Function.update_self]
      exact congrArg (false :: ·) (hf.2.2.2.2.2.2.1 .size)⟩
  | some u =>
    let publicTail := Evaluator.InputBank.fieldBits (wordBits u) ++ tail
    let f := siteOutput false a v (true::publicTail) (rowBits a u ++ rest) s
    let mid := marked f true publicTail
    have hf := siteOutput_frame false a v (true::publicTail) (rowBits a u ++ rest) s
    have hu := siteOutput_frame true a u tail rest mid
    refine ⟨hu.1,hu.2.1,?_⟩
    apply (hu.2.2.2.2.2.2.1 .size).trans
    change marked f true publicTail secondFlag = true :: s secondFlag
    simp only [marked,Function.update_self]
    exact congrArg (true :: ·) (hf.2.2.2.2.2.2.1 .size)

/-- The primary virtual bank seen by the terminal sorter contains exactly the real
canonical emitted array, for either public presence bit. -/
theorem ownerOutput_primary (hw : 2 ≤ w) (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (tail rest : List Bool) (s : Stacks Port) (rs : List (WordRecord w))
    (hb : s closedBlock = List.ofFn ((blockFormat (2^e) hw).encode (RecordBuffer.slots (2^e) rs)))
    (hz : ∀ i, s (.post false i) = []) :
    ownerOutput a v other tail rest s ∘ Port.post false = SitePost.prestate v (incoming a v)
      (outgoing a v) (SortReplay.emittedBlock hw e rs, []) (comparisonBits a v) := by
  cases other with
  | none => exact siteOutput_prestate hw false a v s (false::tail) rest rs hb hz
  | some u =>
    let pt := Evaluator.InputBank.fieldBits (wordBits u) ++ tail
    let f := siteOutput false a v (true::pt) (rowBits a u ++ rest) s
    let mid := marked f true pt
    have real := siteOutput_prestate hw false a v s (true::pt) (rowBits a u ++ rest) rs hb hz
    have virtual := siteOutput_frame true a u tail rest mid
    funext p
    exact (virtual.2.2.2.2.2.2.2 p).trans (congrFun real p)

/-- A present second bank sees the canonical vacant block and its own virtual address,
boundary messages and comparator suffix, independent of the contents of the real block. -/
theorem ownerOutput_secondary (hw : 2 ≤ w) (a : Fields d e w) (v u : Word d)
    (tail rest : List Bool) (s : Stacks Port) (rs : List (WordRecord w))
    (hb : s closedBlock = List.ofFn ((blockFormat (2^e) hw).encode (RecordBuffer.slots (2^e) rs)))
    (hz : ∀ i, s (.post true i) = []) :
    ownerOutput a v (some u) tail rest s ∘ Port.post true = SitePost.prestate u (incoming a u)
      (outgoing a u) (SortReplay.emittedBlock hw e [], []) (comparisonBits a u) := by
  let pt := Evaluator.InputBank.fieldBits (wordBits u) ++ tail
  let f := siteOutput false a v (true::pt) (rowBits a u ++ rest) s
  let mid := marked f true pt
  have hf := siteOutput_frame false a v (true::pt) (rowBits a u ++ rest) s
  exact siteOutput_prestate hw true a u mid tail rest rs (hf.2.2.2.2.2.1.trans hb)
    (fun i => (hf.2.2.2.2.2.2.2 i).trans (hz i))

/-- Quadratic clock envelope for a public router whose address width, word width, bucket,
and physical comparison-bit segment each fit within the processor's input length. -/
theorem loader_time_le (n : ℕ) (other : Option (Word d)) (hd : d ≤ n) (hw : w ≤ n)
    (hH : 2^e ≤ n) (hL : comparisonSize d e w ≤ n) :
    7*comparisonSize d e w + 9*Nat.clog 2 (n+1)+3 +
      (lanes other * siteTime d e w (blockBits (2^e) w) + 2) ≤ 600*(n+1)^2 := by
  have hc : Nat.clog 2 (n+1) ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n))
  have bytes : blockBits (2^e) w ≤ 20*(n*n) := by
    unfold blockBits
    rw [show 4*2^e*5*w = 20*(2^e*w) by ring]
    exact Nat.mul_le_mul_left 20 (Nat.mul_le_mul hH hw)
  have half : siteTime d e w (blockBits (2^e) w) ≤ 100*(n*n) + 143*n+49 := by
    unfold siteTime geometryTime rowTime
    omega
  have hlanes : lanes other ≤ 2 := by cases other <;> simp [lanes]
  have both := Nat.mul_le_mul hlanes half
  nlinarith only [both,hL,hc,Nat.zero_le n,Nat.zero_le (n*n)]

/-- On the processor's genuine public fields and raw links, all paths stop at the same
time. Exactly one return reaches the continuation. Its occupied banks are precisely the
prestates used by the physical sorting proof, and it preserves the two unread suffixes. -/
theorem loader_spec (n : ℕ) (hw₂ : 2 ≤ w) (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (s : Stacks Port) (tail rest : List Bool) (rs : List (WordRecord w))
    (hd : d ≤ n) (hw : w ≤ n) (hH : 2^e ≤ n) (hL : comparisonSize d e w ≤ n)
    (hi : s metadata = metadataBits n e w v other ++ tail)
    (hs : s source = ownerBits a v other ++ rest)
    (ww : (s widthSource).length = w) (bc : (s bucket).length = 2^e) (hc : s .suffixSize = [])
    (hb : s (.entry (.inl .bits)) = []) (hh : s (.entry (.inl .high)) = [])
    (htmp : s (.entry (.inl .scratch)) = []) (hm : s (.work .count) = [])
    (ht : s (.work .tmp) = []) (hz : ∀ b i, s (.post b i) = [])
    (hblock : s closedBlock = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) rs))) :
    ∃ t ≤ 600*(n+1)^2, ∃ out, loader.Runs t s out ∧
      out metadata = tail ∧ out source = rest ∧ out secondFlag = other.isSome :: s secondFlag ∧
      out ∘ Port.post false = SitePost.prestate v (incoming a v) (outgoing a v)
        (SortReplay.emittedBlock hw₂ e rs, []) (comparisonBits a v) ∧
      (∀ u, other = some u → out ∘ Port.post true = SitePost.prestate u (incoming a u)
        (outgoing a u) (SortReplay.emittedBlock hw₂ e [], []) (comparisonBits a u)) ∧
      (∀ c fuel, loader.body.count c (fuel+t) s = c fuel out) ∧
      ∀ c fuel, loader.body.AllStops c (fuel+t) s ↔ c fuel out := by
  let suffix := Evaluator.InputBank.fieldBits (wordBits v) ++ (secondId other ++ tail)
  let mid := sized s (comparisonSize d e w) suffix
  let out := ownerOutput a v other tail rest mid
  have hb' : mid closedBlock = _ := hblock
  have hz' (b i) : mid (.post b i) = [] := by simpa [mid,sized] using hz b i
  obtain ⟨t,tt,run⟩ := loader_runs n a v other s tail rest hL hi hs ww bc hc hb hh htmp hm ht hz
  have hlen : (s closedBlock).length = blockBits (2^e) w := by rw [hblock,List.length_ofFn]; rfl
  rw [hlen] at tt
  obtain ⟨hmeta,stream,flag⟩ := ownerOutput_frame a v other tail rest mid
  refine ⟨t,tt.trans (loader_time_le n other hd hw hH hL),out,run,hmeta,stream,flag,
    ownerOutput_primary hw₂ a v other tail rest mid rs hb' (hz' false),?_,run.count_eq,run.allStops_iff⟩
  rintro u rfl
  exact ownerOutput_secondary hw₂ a v u tail rest mid rs hb' (hz' true)

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamContractionWires
section
/-! # One team's exact fixed interior wire layout

Real processors read any existing incoming and outgoing handoff frames first, followed
by their own virtual sorter block and, if assigned, one padding block. Unused positions
are pinned zero. Each freely summed wire is an actual frame bit, boundary bit or Batcher
send bit; endpoint clamps and padding never introduce a summation index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open VPVNP BurstRAM RAMLayout RAMTape TeamTapeInputRoute
open TeamTapeSorting (Fields)

/-- One word for the program counter and one for the cumulative clock in addition to the
register file; the separate status bit canonically encodes an accepted halt. -/
abbrev frameWidth (k w : ℕ) := 1+(k+2)*w

/-- Interior edge names of one team. The actual RAM width and physical sort word width
are separate parameters, allowing an extra address-phase bit in the sorter. -/
abbrev Edge (r k w e W : ℕ) :=
  (Fin (r-1) × Fin (frameWidth k w)) ⊕ SortEdge (Nat.clog 2 r) e W

variable {r k w e W : ℕ}

/-- All raw shared bits, without duplicate endpoint copies, are in bijection with the
raw register frames and the sorter fields. -/
def edgeEquiv : (Edge r k w e W → Bool) ≃
    (Fin (r-1) → Fin (frameWidth k w) → Bool) × Fields (Nat.clog 2 r) e W :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    ((Equiv.curry _ _ _).prodCongr sortEquiv)

/-- Primary virtual index of a real processor. -/
def primary (j : Fin r) : Word (Nat.clog 2 r) := j.castLE (Nat.le_pow_clog (by decide) r)

/-- At most one additional padded virtual index belongs to the same real owner. -/
def secondary (j : Fin r) : Option (Word (Nat.clog 2 r)) :=
  if h : j.val+r < 2^Nat.clog 2 r then some ⟨j.val+r,h⟩ else none

/-- All virtual blocks are assigned once, under the same owner map as the Batcher verifier. -/
theorem owned_iff (hr : 0 < r) (j : Fin r) (v : Word (Nat.clog 2 r)) :
    TeamSorting.owner hr v = j ↔ v = primary j ∨ secondary j = some v := by
  by_cases hv : v.val < r
  · simp only [TeamSorting.owner,dite_eq_left hv]
    constructor
    · intro h; left; apply Fin.ext; exact congrArg (Fin.val (n := r)) h
    · rintro (rfl|he)
      · rfl
      · unfold secondary at he
        split at he
        · cases he; change j.val+r < r at hv; omega
        · contradiction
  · simp only [TeamSorting.owner,dite_eq_right hv]
    constructor
    · intro h
      have he := congrArg Fin.val h
      change v.val-r = j.val at he
      have add : j.val+r = v.val := by omega
      right; simp [secondary,add,v.isLt]
    · rintro (rfl|he)
      · exact (hv j.isLt).elim
      · unfold secondary at he
        split at he
        · cases he; apply Fin.ext; change j.val+r-r = j.val; omega
        · contradiction

/-- Existing boundary index for a received or transmitted register frame. At either
missing endpoint the physical processor obtains no interior bytes from this field. -/
def frameIndex (receive : Bool) (j : Fin r) : Option (Fin (r-1)) :=
  if receive then
    if h : 0 < j.val then some ⟨j.val-1,by have := j.isLt; omega⟩ else none
  else if h : j.val+1 < r then some ⟨j.val,by omega⟩ else none

/-- The frame received by processor `j+1` is exactly the frame sent by processor `j`. -/
theorem adjacent_frame (j : Fin (r-1)) :
    frameIndex false (⟨j.val, by have := j.isLt; omega⟩ : Fin r) =
      frameIndex true ⟨j.val+1,by have := j.isLt; omega⟩ := by
  have hj := j.isLt
  simp [frameIndex,show j.val+1 < r by omega]

/-- Shared bit positions of one existing register frame, or no positions at an absent
boundary. -/
def frameSlots (receive : Bool) (j : Fin r) : List (Option (Edge r k w e W)) :=
  (frameIndex receive j).elim [] (fun i => List.ofFn (fun t => some (.inl (i,t))))

/-- Read a sender-indexed raw register frame at one real site. -/
def frameInput (fs : Fin (r-1) → Fin (frameWidth k w) → Bool) (receive : Bool) (j : Fin r) : List Bool :=
  (frameIndex receive j).elim [] (fun i => List.ofFn (fs i))

private theorem frames_read (f : Edge r k w e W → Bool) (receive : Bool) (j : Fin r) :
    (frameSlots receive j).map (fun i => i.elim false f) = frameInput (edgeEquiv f).1 receive j := by
  cases h : frameIndex receive j <;> simp [frameSlots,frameInput,h,List.map_ofFn,Function.comp_def]
  rfl

/-- Interior fields before padding, in physical read order for the site compiler. -/
def activeSlots (j : Fin r) : List (Option (Edge r k w e W)) :=
  frameSlots true j ++ frameSlots false j ++
    ((sortSlots (primary j)) ++ (secondary j).elim [] sortSlots).map (Option.map Sum.inr)

/-- Fixed common number of interior positions sufficient for every real processor. -/
def innerWidth (r k w e W : ℕ) :=
  2*frameWidth k w + 2*(10*W + comparisonSize (Nat.clog 2 r) e W)

private theorem frameSlots_le (receive : Bool) (j : Fin r) :
    (frameSlots receive j : List (Option (Edge r k w e W))).length ≤ frameWidth k w := by
  cases h : frameIndex receive j <;> simp [frameSlots,h]

/-- Both endpoint payloads and at most two virtual routing chunks fit the declared
fixed-width interior field. -/
theorem activeSlots_le (j : Fin r) :
    (activeSlots j : List (Option (Edge r k w e W))).length ≤ innerWidth r k w e W := by
  have h₁ := frameSlots_le (k := k) (w := w) (e := e) (W := W) true j
  have h₂ := frameSlots_le (k := k) (w := w) (e := e) (W := W) false j
  cases h : secondary j <;> simp only [activeSlots,List.length_append,List.length_map,h,
    Option.elim_none,Option.elim_some,List.length_nil,sortSlots_length,innerWidth] <;> omega

/-- The interior layout argument to the actual `Diagonal.Layout.slots`. Reading beyond the
active local fields supplies only pinned zeros. -/
def ownerSlots (j : Fin r) (i : Fin (innerWidth r k w e W)) : Option (Edge r k w e W) :=
  ((activeSlots j)[i.val]?).join

private theorem ownerList (j : Fin r) : List.ofFn (ownerSlots (k := k) (w := w) (e := e) (W := W) j) =
    activeSlots j ++ List.replicate (innerWidth r k w e W - (activeSlots j : List (Option (Edge r k w e W))).length) none := by
  have h := activeSlots_le (k := k) (w := w) (e := e) (W := W) j
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_replicate]; omega
  · intro i hi hj
    rw [List.getElem_ofFn]
    by_cases hx : i < (activeSlots j : List (Option (Edge r k w e W))).length
    · rw [List.getElem_append_left hx]
      simp [ownerSlots,List.getElem?_eq_getElem hx]
    · rw [List.getElem_append_right (by omega),List.getElem_replicate]
      simp [ownerSlots,List.getElem?_eq_none (Nat.le_of_not_gt hx)]

private theorem sortRead (f : Edge r k w e W → Bool) (v : Word (Nat.clog 2 r)) :
    (sortSlots v).map (fun i : Option (SortEdge (Nat.clog 2 r) e W) => (i.map Sum.inr).elim false f) =
      rowBits (edgeEquiv f).2 v := by
  have he (i : Option (SortEdge (Nat.clog 2 r) e W)) :
      (i.map Sum.inr).elim false f = i.elim false (fun z => f (.inr z)) := by cases i <;> rfl
  simp only [he]
  exact sortSlots_read (fun z => f (.inr z)) v

/-- Exact bits consumed by the handoff and sorting parsers, including the common
trailing zero-clamp padding. Interior variables are never used to supply these clamps. -/
theorem ownerSlots_read (f : Edge r k w e W → Bool) (j : Fin r) :
    List.ofFn (fun i => (ownerSlots j i).elim false f) =
      frameInput (edgeEquiv f).1 true j ++ frameInput (edgeEquiv f).1 false j ++
      ownerBits (edgeEquiv f).2 (primary j) (secondary j) ++
      List.replicate (innerWidth r k w e W - (activeSlots j : List (Option (Edge r k w e W))).length) false := by
  change List.ofFn ((fun i : Option (Edge r k w e W) => i.elim false f) ∘ ownerSlots j) = _
  rw [← List.map_ofFn,ownerList,List.map_append,List.map_replicate]
  cases h : secondary j <;> simp only [activeSlots,List.map_append,List.map_map,Function.comp_def,frames_read,
    h,Option.elim_some,Option.elim_none,sortRead,ownerBits,List.append_nil]

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamContractionWireScale
section
/-! # Sublinear interior width of the actual successor and paired-record topology

Each logical input-memory word or instruction probe uses two slots. A height
`clog 2 (2H)` therefore accommodates three blocks of header plus one of instructions in
`4·2^e` slots. The physical sorter width has one extra bit for the read/write ordinal.
Both effects and both possible virtual blocks fit a single uniform little-o estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open TeamScales TeamTapeInputRoute Filter

/-- Physical bucket exponent for doubled read/write slots. -/
abbrev sortExponent (H : ℕ) := Nat.clog 2 (2*H)

/-- Room for the two slots of every initialization and execution probe at a processor. -/
theorem paired_slots_fit (H : ℕ) : 2*(3*H+H) ≤ 4*2^sortExponent H := by
  calc
    _ = 4*(2*H) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)

private theorem index_width {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    Nat.clog 2 r+1 ≤ logWidth r n := by
  have hd : Nat.clog 2 (2*r) = Nat.clog 2 r+1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega),show (2*r+2-1)/2 = r by omega]
  rw [← hd]
  have he : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  rw [he]
  exact Nat.clog_mono_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hn))

/-- All register-frame, comparator and boundary bits counted at their true physical
width, including the actual global zero clamps. -/
theorem innerWidth_bound {r n H : ℕ} (hr : 0 < r) (hn : 0 < n) (hH : 0 < H) (k D : ℕ) :
    let B := logWidth r n ^ D
    innerWidth r k B (sortExponent H) (B+1) ≤ (2*k+686)*H*logWidth r n^(D+2) := by
  intro B
  let L := logWidth r n
  let V := H*B*L^2
  have hd := index_width hr hn
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hB : 1 ≤ B := Nat.one_le_pow _ _ hL
  have hsq : 1 ≤ L^2 := Nat.one_le_pow _ _ hL
  have hb : B ≤ V := (Nat.le_mul_of_pos_left _ hH).trans (Nat.le_mul_of_pos_right _ hsq)
  have hp : 2^sortExponent H ≤ 4*H := (TeamSorting.padding_lt_twice (show 0 < 2*H by omega)).le.trans_eq (by ring)
  have choose : (Nat.clog 2 r+1).choose 2 ≤ L^2 := by
    rw [Nat.choose_two_right,pow_two]
    exact (Nat.div_le_self ..).trans (Nat.mul_le_mul hd (by dsimp [L]; omega))
  have hs : comparisonSize (Nat.clog 2 r) (sortExponent H) (B+1) ≤ 320*V := by
    calc
      _ ≤ 40*(4*H)*(2*B)*L^2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) (by omega)) choose
      _ = _ := by unfold V; ring
  have hf : frameWidth k B ≤ (k+3)*V := by
    change 1+(k+2)*B ≤ (k+3)*V
    rw [show (k+3)*V = (k+2)*V+V by ring]
    have hmul := Nat.mul_le_mul_left (k+2) hb
    omega
  have he : (2*k+686)*H*logWidth r n^(D+2) = (2*k+686)*V := by
    unfold V B L; rw [pow_add]; ring
  rw [he]
  unfold innerWidth
  rw [show (2*k+686)*V = 2*((k+3)*V)+680*V by ring]
  omega

/-- The actual interior-slot count is `o(n)`: one positive team-size exponent works for
every constant multiple of this precise layout, uniformly over all positive teams of
size at most `2^(n^ω)`. -/
theorem eventually_innerWidth (k D : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r →
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ω) →
      c*innerWidth r k (logWidth r n^D) (sortExponent (block ξ n)) (logWidth r n^D+1) ≤ n := by
  obtain ⟨ω,hω,hpoly⟩ := eventually_sorting_links (D+2) hξ
  refine ⟨ω,hω,fun c => ?_⟩
  filter_upwards [hpoly (c*(2*k+686)), eventually_ge_atTop 1] with n hcap hn
  intro r hr hrmax
  have hH : 0 < block ξ n := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using
      Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n : ℝ)) (show 0 ≤ 1-ξ/3 by linarith)
  refine (Nat.mul_le_mul_left c (innerWidth_bound hr hn hH k D)).trans ?_
  simpa only [Nat.mul_assoc] using hcap r hr hrmax

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRouteVerify
section
/-! # Validating the occupied physical sorter banks selected by the router

The saved public presence bit selects the ordinary checker or the conjunction of two
virtual-site checkers. Each canonicality guard has separate scratch; the bank of each
post-pass is wired directly to the router output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute.Verify

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization TeamTapeSorting

attribute [local instance] TeamTapeSorting.portDecidableEq

/-- Guard scratch for the two virtual blocks alongside the router's actual stacks. -/
abbrev Port := (Bool × Sorter.Port) ⊕ TeamTapeInputRoute.Port

/-- The canonicality guard and sorter on each lane share the physical bank prepared by
the owner, with disjoint scratch. -/
def lanePort (b : Bool) : TeamTapeSorting.Port → Port
  | .inl k => .inl (b,k)
  | .inr k => .inr (.post b k)

private theorem lane_inj (b : Bool) : Function.Injective (lanePort b) := by
  rintro (k | k) (j | j) h <;> simp_all [lanePort]

private def lanePair (p : Bool × TeamTapeSorting.Port) := lanePort p.1 p.2

private theorem pair_inj : Function.Injective lanePair := by
  rintro ⟨b, k | k⟩ ⟨c, j | j⟩ h <;> simp_all [lanePair,lanePort]

private abbrev presence : Port := .inr secondFlag
private def one := TeamTapeSorting.program.onPorts (lanePort false)
private def two := (Lanes.both TeamTapeSorting.program).onPorts lanePair

/-- One closed checker on the primary bank, or two closed checks linked by the accepting
halt of the first. The selector is the actual bit retained by the metadata parser. -/
def terminal : FiniteRoutine Port := .ofRoutine
  (Routine.popCase presence (Routine.halt false) one.body two.body)

private theorem stops_choice {K Q R : Type} [DecidableEq K] (k : K) (low : Routine K Q)
    (high : Routine K R) (b : Bool) (s : Stacks K) (rest : List Bool) (h : s k = b :: rest)
    (c : ℕ → Stacks K → Prop) (t : ℕ) :
    (Routine.popCase k (Routine.halt false) low high).AllStops c (t+1) s ↔
      if b then high.AllStops c t (Function.update s k rest)
      else low.AllStops c t (Function.update s k rest) := by
  let outer := Routine.popCase k (Routine.halt false) low high
  change outer.AllStopsFrom c (t+1) (some outer.entry) s ↔ _
  rw [Routine.AllStopsFrom]
  cases b with
  | false =>
    simpa only [outer,Routine.popCase,h,List.head?_cons,List.tail_cons,Function.comp_apply,
      Option.elim_some,Routine.allStopsFrom_none,Bool.false_eq_true,ite_false] using
      Routine.allStopsFrom_install outer low (Sum.inr ∘ Sum.inr ∘ Sum.inl) none (fun _ => rfl)
        c t (some low.entry) (Function.update s k rest)
  | true =>
    simpa only [outer,Routine.popCase,h,List.head?_cons,List.tail_cons,Function.comp_apply,
      Option.elim_some,Routine.allStopsFrom_none,ite_true] using
      Routine.allStopsFrom_install outer high (Sum.inr ∘ Sum.inr ∘ Sum.inr) none (fun _ => rfl)
        c t (some high.entry) (Function.update s k rest)

variable {d e w : ℕ}

/-- Local message formatting and memory consistency at one virtual block. -/
def valid (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (a : Fields d e w)
    (x : ℕ → Option (WordRecord w)) (v : Word d) : Prop :=
  FormatAt hw hc a v ∧ MemoryAt (memory hw hc a) v (RAMSort.block (2+e) v.val (wire x))

/-- The conjunction of the checks on precisely the virtual blocks of the real owner. -/
def ownerValid (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (a : Fields d e w)
    (x : ℕ → Option (WordRecord w)) (v : Word d) (other : Option (Word d)) : Prop :=
  valid hw hc a x v ∧ ∀ u, other = some u → valid hw hc a x u

/-- For every clock above the two-site budget the branch selected by the public flag
checks exactly the owner's occupied banks. Every branch halts. -/
theorem terminal_spec (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (a : Fields d e w)
    (x : ℕ → Option (WordRecord w)) (v : Word d) (other : Option (Word d))
    (s : Stacks Port) (tail : List Bool) (hflag : s presence = other.isSome :: tail)
    (hfirst : s ∘ lanePort false = siteInput hw a v x)
    (hsecond : ∀ u, other = some u → s ∘ lanePort true = siteInput hw a u x)
    (t : ℕ) (ht : 2*siteBudget d e w+1 ≤ t) :
    (∀ c, terminal.body.count c t s =
      @ite ℕ (ownerValid hw hc a x v other) (Classical.propDecidable _) 1 0) ∧
    ∀ c, terminal.body.AllStops c t s := by
  classical
  let n := t-1
  let next := Function.update s presence tail
  have he : t = n+1 := by dsimp [n]; omega
  have hn : siteBudget d e w ≤ n := by dsimp [n]; omega
  have eq (b : Bool) : next ∘ lanePort b = s ∘ lanePort b := by
    funext k; cases k <;> simp [next,lanePort]
  cases other with
  | none =>
    have hr := program_spec hw hc a v x n hn
    have ec (c) : one.body.count c n next =
        @ite ℕ (valid hw hc a x v) (Classical.propDecidable _) 1 0 := by
      rw [one, FiniteRoutine.count_onPorts _ _ (lane_inj false), eq, hfirst]
      exact hr.1 _
    have es (c) : one.body.AllStops c n next := by
      rw [one, FiniteRoutine.allStops_onPorts _ _ (lane_inj false), eq, hfirst]; exact hr.2 _
    constructor
    · intro c
      change (Routine.popCase presence (Routine.halt false) one.body two.body).count c t s = _
      rw [he, Routine.count_popCase, hflag]
      simpa [ownerValid] using ec c
    · intro c
      rw [he]
      exact (stops_choice presence one.body two.body false s tail hflag c n).mpr (es c)
  | some u =>
    let k := siteBudget d e w
    let m := n-k
    have hm : k ≤ m := by dsimp [m,k,n]; omega
    have hk : n = k+m := by dsimp [m,k]; omega
    let bank := next ∘ lanePair
    have hi₀ : bank ∘ Prod.mk false = siteInput hw a v x := (eq false).trans hfirst
    have hi₁ : bank ∘ Prod.mk true = siteInput hw a u x := (eq true).trans (hsecond u rfl)
    let I (p : Word d) := @ite ℕ (valid hw hc a x p) (Classical.propDecidable _) 1 0
    have first : (∀ c, TeamTapeSorting.program.body.count c k (bank ∘ Prod.mk false) = I v) ∧
        ∀ c, TeamTapeSorting.program.body.AllStops c k (bank ∘ Prod.mk false) := by
      rw [hi₀]; exact program_spec hw hc a v x k le_rfl
    have second : ∀ t ≥ m, (∀ c, TeamTapeSorting.program.body.count c t (bank ∘ Prod.mk true) = I u) ∧
        ∀ c, TeamTapeSorting.program.body.AllStops c t (bank ∘ Prod.mk true) := by
      intro t ht; rw [hi₁]; exact program_spec hw hc a u x t (hm.trans ht)
    have checks := Lanes.both_spec TeamTapeSorting.program bank k m (I v) (I u) first second
    have answer : I v * I u = @ite ℕ (ownerValid hw hc a x v (some u)) (Classical.propDecidable _) 1 0 := by
      by_cases hv : valid hw hc a x v <;> by_cases hu : valid hw hc a x u <;> simp [I,ownerValid,hv,hu]
    have ec (c) : two.body.count c n next = I v * I u := by
      rw [two, FiniteRoutine.count_onPorts _ _ pair_inj, hk]; exact checks.1 _
    have es (c) : two.body.AllStops c n next := by
      rw [two, FiniteRoutine.allStops_onPorts _ _ pair_inj, hk]; exact checks.2 _
    constructor
    · intro c
      change (Routine.popCase presence (Routine.halt false) one.body two.body).count c t s = _
      rw [he,Routine.count_popCase,hflag]
      exact (ec c).trans answer
    · intro c
      rw [he]
      exact (stops_choice presence one.body two.body true s tail hflag c n).mpr (es c)

end TeamTapeInputRoute.Verify

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRouteProcessor
section
/-! # One closed sorter from the physical owner streams and emitted record array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute.Verify

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization TeamTapeSorting

attribute [local instance] TeamTapeSorting.portDecidableEq

/-- Stage all of the owner's virtual banks, then use the actual saved flag to run the
correct number of complete physical sorters. -/
def processor : FiniteRoutine Port := (loader.onPorts Sum.inr).followedBy terminal

/-- The processor's two canonicality guard workspaces start empty, alongside the real
parser and closed record-buffer stacks. -/
def initial (s : Stacks TeamTapeInputRoute.Port) : Stacks Port := Sum.elim (fun _ => []) s

variable {d e w : ℕ}

private theorem bank_eq (hw : 2 ≤ w) (lane : Bool) (a : Fields d e w) (v : Word d)
    (rows : Word d → List (WordRecord w)) (out : Stacks TeamTapeInputRoute.Port)
    (h : out ∘ TeamTapeInputRoute.Port.post lane = SitePost.prestate v (incoming a v) (outgoing a v)
      (SortReplay.emittedBlock hw e (rows v),[]) (comparisonBits a v)) :
    initial out ∘ lanePort lane = siteInput hw a v (rowInput e rows) := by
  rw [siteInput,rawBlock_eq_emitted]
  funext p; cases p with
  | inl => rfl
  | inr => exact congrFun h _

/-- Starting from the raw metadata, incident link bits, and closed physical record array,
the owner checker counts exactly the joint local memory/format decision on its assigned
virtual blocks. It halts on all paths, including inconsistent or malformed link messages. -/
theorem processor_spec (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w)
    (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (rows : Word d → List (WordRecord w)) (empty : ∀ u, other = some u → rows u = [])
    (s : Stacks TeamTapeInputRoute.Port) (tail rest : List Bool) (hd : d ≤ n) (hw : w ≤ n)
    (hH : 2^e ≤ n) (hL : comparisonSize d e w ≤ n)
    (hi : s metadata = metadataBits n e w v other ++ tail) (hs : s source = ownerBits a v other ++ rest)
    (ww : (s widthSource).length = w) (bc : (s bucket).length = 2^e) (hc : s .suffixSize = [])
    (hb : s (.entry (.inl .bits)) = []) (hh : s (.entry (.inl .high)) = [])
    (htmp : s (.entry (.inl .scratch)) = []) (hm : s (.work .count) = [])
    (ht : s (.work .tmp) = []) (hz : ∀ b i, s (.post b i) = [])
    (hblock : s closedBlock = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))))
    (fuel : ℕ) (hbudget : 600*(n+1)^2 + 2*siteBudget d e w+1 ≤ fuel) :
    (∀ c, processor.body.count c fuel (initial s) =
      @ite ℕ (ownerValid hw₂ cap a (rowInput e rows) v other) (Classical.propDecidable _) 1 0) ∧
      ∀ c, processor.body.AllStops c fuel (initial s) := by
  obtain ⟨t,bound,out,run,_,_,hflag,hfirst,hsecond,_,_⟩ :=
    loader_spec n hw₂ a v other s tail rest (rows v) hd hw hH hL hi hs ww bc hc hb hh htmp hm ht hz hblock
  have frame : (loader.onPorts Sum.inr).Runs t (initial s) (initial out) := by
    apply loader.runs_onPorts_framed Sum.inr_injective run (fun _ => rfl) (fun _ => rfl)
    rintro (k|k) h
    · rfl
    · exact (h k rfl).elim
  have hreal := bank_eq hw₂ false a v rows out hfirst
  have hvirtual (u : Word d) (hu : other = some u) := bank_eq hw₂ true a u rows out
    (by simpa only [empty u hu] using hsecond u hu)
  have hx := terminal_spec hw₂ cap a (rowInput e rows) v other (initial out) _ hflag hreal hvirtual
    (fuel-t) (by omega)
  have he : fuel = (fuel-t)+t := by omega
  constructor
  · intro c
    change ((loader.onPorts Sum.inr).body.followedBy terminal.body).count c fuel (initial s) = _
    rw [Routine.count_followedBy, he, frame.count_eq]
    exact hx.1 _
  · intro c
    change ((loader.onPorts Sum.inr).body.followedBy terminal.body).AllStops c fuel (initial s)
    rw [Routine.allStops_followedBy, he, frame.allStops_iff]
    exact hx.2 _

end TeamTapeInputRoute.Verify

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamContractionWireChecks
section
/-! # Unique physical interior bits for a fixed chronological path and register handoffs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open VPVNP BurstRAM RAMTape RAMSerialization
open TeamTapeSorting TeamTapeInputRoute.Verify
open scoped Classical
attribute [local instance] TeamTapeSorting.portDecidableEq

variable {r k w e W : ℕ}

/-- Checking the primary and all present padding blocks on their real owners is exactly
checking every virtual block once. -/
theorem allOwners_iff (hr : 0 < r) (hw : 2 ≤ W) (hc : 2^(Nat.clog 2 r)*2^e < 2^W)
    (a : Fields (Nat.clog 2 r) e W) (x : ℕ → Option (WordRecord W)) :
    (∀ j : Fin r, ownerValid hw hc a x (primary j) (secondary j)) ↔
      ∀ v, valid hw hc a x v := by
  constructor
  · intro checks v
    let j := TeamSorting.owner hr v
    rcases (owned_iff hr j v).mp rfl with h | h
    · rw [h]; exact (checks j).1
    · exact (checks j).2 v h
  · intro checks j; exact ⟨checks _,fun v _ => checks v⟩

/-- Fixed-length canonical shared register assignment, retaining every bit of each
internal successor frame. -/
def frameAssignment (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (j : Fin (r-1))
    (i : Fin (frameWidth k w)) : Bool := (frames j).bits[i.val]'((frames j).bits_length.symm ▸ i.isLt)

/-- Every real successor frame is read in its original bit order, with no unused bits. -/
theorem frameAssignment_bits (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (j : Fin (r-1)) :
    List.ofFn (frameAssignment frames j) = (frames j).bits := by
  apply List.ext_getElem
  · simp [frameWidth,TeamTapeHandoff.Frame.bits_length]
  · intro i hi hj; rw [List.getElem_ofFn]; rfl

/-- The unique successor-frame assignment and the accepted physical sorting fields
together determine exactly one full assignment on the paper's interior wire indices.
Conversely the local memory checks force the old words, including old words on writes. -/
theorem unique_interior_iff (hr : 0 < r) (hw : 2 ≤ W) (hc : 2^(Nat.clog 2 r)*2^e < 2^W)
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (rows : Fin r → List (TeamRecords.Record (Word W)))
    (hf : ∀ j, ∀ z ∈ rows j, ProbeFits z) (hfit : ∀ j, 2*(rows j).length ≤ 4*2^e)
    {actions : List (TeamRecords.Access (Word W))} {records : List (TeamRecords.Record (Word W))}
    (hmatches : TeamRecords.Matches actions records) (timed : TeamRecords.Timed actions)
    (perm : records.Perm (List.ofFn rows).flatten) :
    let x := rowInput e (padRows fun j => packRow (rows j) (hf j))
    (∃! links : Edge r k w e W → Bool,
      (∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ∧
      ∀ j, ownerValid hw hc (edgeEquiv links).2 x (primary j) (secondary j)) ↔
      records = TeamRecords.transcript (fun _ => 0) actions := by
  intro x
  let T := siteBudget (Nat.clog 2 r) e W
  let Good (a : Fields (Nat.clog 2 r) e W) := ∀ v, program.body.count (fun _ _ => 0) T (siteInput hw a v x) = 1
  have hs : (∃! a, Good a) ↔ records = TeamRecords.transcript (fun _ => 0) actions :=
    existsUnique_rowBits hw hc rows hf hfit hmatches timed perm T le_rfl
  have hg (a : Fields (Nat.clog 2 r) e W) : Good a ↔ ∀ j, ownerValid hw hc a x (primary j) (secondary j) := by
    rw [allOwners_iff hr]
    apply forall_congr'
    intro v
    have eq := (program_spec hw hc a v x T le_rfl).1 (fun _ _ => 0)
    rw [eq]
    change (@ite ℕ (valid hw hc a x v) (Classical.propDecidable _) 1 0 = 1) ↔ _
    simp
  let F := frameAssignment frames
  have hframe (links : Edge r k w e W → Bool) :
      (∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ↔ (edgeEquiv links).1 = F := by
    constructor
    · intro h; funext j
      exact List.ofFn_injective ((h j).trans (frameAssignment_bits frames j).symm)
    · intro h j; rw [h]; exact frameAssignment_bits frames j
  rw [← hs]
  constructor
  · rintro ⟨links,hl,unique⟩
    refine ⟨(edgeEquiv links).2,(hg _).mpr hl.2,?_⟩
    intro a ha
    let other := edgeEquiv.symm (F,a)
    have eq : edgeEquiv other = (F,a) := edgeEquiv.apply_symm_apply _
    have hother := unique other ⟨(hframe other).mpr (congrArg Prod.fst eq),
      (hg _).mp (by rwa [eq])⟩
    exact (congrArg Prod.snd eq).symm.trans (congrArg (fun z => (edgeEquiv z).2) hother)
  · rintro ⟨a,ha,unique⟩
    let links := edgeEquiv.symm (F,a)
    have eq : edgeEquiv links = (F,a) := edgeEquiv.apply_symm_apply _
    refine ⟨links,⟨(hframe links).mpr (congrArg Prod.fst eq),(hg _).mp (by rwa [eq])⟩,?_⟩
    intro other ho
    apply edgeEquiv.injective
    rw [eq]
    exact Prod.ext ((hframe other).mp ho.1) (unique _ ((hg _).mpr ho.2))

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteConsistencyLinks
section
/-! # Individual accepted assignments of physical sorter and handoff links

For a fixed path and its emitted records, even a single successful interior assignment
forces the native old-word transcript and the canonical register and sorting messages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP BurstRAM RAMTape RAMLayout RAMMemory RAMSerialization RAMSort RAMBoundary
open TeamContraction.Wires TeamTapeSorting TeamTapeInputRoute.Verify
open scoped Classical

variable {r k w e W : ℕ}

/-- The actual canonical transmitted bits for a fixed array of emitted words and the
computed register frames at the internal real-site boundaries. -/
def canonicalLinks (hw : 2 ≤ W) (frames : Fin (r-1) → TeamTapeHandoff.Frame w k)
    (x : ℕ → Option (WordRecord W)) : Edge r k w e W → Bool :=
  edgeEquiv.symm (frameAssignment frames,
    encodeFields hw (actualMemoryMessages (2+e) (Nat.clog 2 r) (wire x)) (actualFits x))

/-- For each individual raw interior assignment, acceptance at every real owner forces
the native memory history and every canonical register and sorting bit. Conversely
those canonical bits pass all local checks whenever the guesses are the native history. -/
theorem valid_links_iff (hr : 0 < r) (hw : 2 ≤ W) (hc : 2^(Nat.clog 2 r)*2^e < 2^W)
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (x : ℕ → Option (WordRecord W))
    {es : List (TeamRecords.Access (Word W))} {rs : List (TeamRecords.Record (Word W))}
    (he : TeamRecords.Matches es rs) (ht : TeamRecords.Timed es)
    (hp : (rs.flatMap TeamRecords.pair).Perm (occupied ((2+e)+Nat.clog 2 r) x))
    (links : Edge r k w e W → Bool) :
    ((∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ∧
      ∀ j, ownerValid hw hc (edgeEquiv links).2 x (primary j) (secondary j)) ↔
      links = canonicalLinks hw frames x ∧ rs = TeamRecords.transcript (fun _ => 0) es := by
  let m := actualMemoryMessages (2+e) (Nat.clog 2 r) (wire x)
  have hf : m.FitsWord := actualFits x
  rw [allOwners_iff hr]
  simp only [valid,forall_and]
  rw [pairedMemory_iff_transcript x _ he ht hp]
  constructor
  · rintro ⟨f,fmt,mem,history⟩
    refine ⟨edgeEquiv.injective ?_,history⟩
    rw [canonicalLinks,Equiv.apply_symm_apply]
    apply Prod.ext
    · funext j; exact List.ofFn_injective ((f j).trans (frameAssignment_bits frames j).symm)
    · exact fields_eq_encode hw hc _ m hf fmt mem
  · rintro ⟨rfl,hist⟩
    simp only [canonicalLinks,Equiv.apply_symm_apply]
    exact ⟨frameAssignment_bits frames,format_encode hw hc m hf,memory_encode hw hc m hf,hist⟩

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI
end
