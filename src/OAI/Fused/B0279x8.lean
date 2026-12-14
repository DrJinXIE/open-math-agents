-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0262x12
import OAI.Computability.BorderVNP.TeamSiteProcessorRowIff
import OAI.Fused.B0248x0
import OAI.Fused.B0261x6
import OAI.Computability.BorderVNP.FragmentBucketPrefix
import OAI.Fused.B0248x2
import OAI.Fused.B0208
import OAI.Fused.B0222
import OAI.Fused.B0266x0

-- SOURCE OAI.Computability.BorderVNP.TeamContractionAllPaths
section
/-! # The unique physical extension of every native team path

The signed sum only observes nonzero accepting leaves. The processor also has
an unmasked memory-check verdict before it reports its path contribution. Using
that verdict includes valid paths whose private factors multiply to zero. The
bijection below retains all physical link bits, all exact local choices and all
three possible local weights.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSite TeamSiteEvents TeamSiteConsistency TeamSiteTraversal TeamContraction.Wires
open TeamPrivateFragment TeamTapeHandoff

variable {R r t d link inner n p regs k a e w m g : ℕ} {Q Γ : Type}

/-- One concrete team assignment, with the exact choices and path factor at each site. -/
structure LocalScripts (r : ℕ) (E : Type*) where
  /-- Physically shared interior bits. -/
  links : E → Bool
  /-- Ordered native and probe choices at each site. -/
  bits : Fin r → List Bool
  /-- Signed local contribution; `none` is an absorbed zero. -/
  sign : Fin r → Option Bool

variable (M : Setup r w p regs k a e) (G : Wiring R r t d link inner n (Edge r regs w e (w+1)))
    (lib : Fin a → Macro Q Γ m g) (pin : Fin d → Bool) (team : Fin (R+1))

/-- The physical run reaches the successful unmasked sorting terminal of the full
processor code, with no surplus binary choices. Its local coefficient can be zero. -/
def checkedSite (ext : Exterior R r link → Bool) (int : Edge r regs w e (w+1) → Bool)
    (j : Fin r) (bits : List Bool) (sign : Option Bool) : Prop :=
  ∃ h < n^36, ∃ q b, StackRuns (replay (Processor.code M.program lib)) h (Processor.start,bits)
    (StackCompiler.labeledInput Layout.input (G.input pin ext int team j)) (q,[]) b ∧ Processor.Row.Checked q sign

/-- A legitimate distributed path tests its physical output frame and all memory
messages, including after a zero private weight. -/
def FullyChecked (ext : Exterior R r link → Bool) (s : LocalScripts r (Edge r regs w e (w+1))) : Prop :=
  ∀ j, checkedSite M G lib pin team ext s.links j (s.bits j) (s.sign j)

/-- Dictionary for the unmasked physical verdict on every supplied canonical predecessor. -/
def CheckedDictionary (ext : Exterior R r link → Bool) : Prop :=
  ∀ int j f, Reads (edgeEquiv int).1 M.first j f → ∀ bits sign,
    checkedSite M G lib pin team ext int j bits sign ↔
      ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
        Writes (edgeEquiv int).1 j out ∧ sorted M.width M.sorter M.input int j f es ∧
        bits = chunkBits es ∧ chunkSign (some false) es = sign

/-- Complete physical spelling determined by the native history. -/
def scripts (z : RawHistory r regs w e) : LocalScripts r (Edge r regs w e (w+1)) :=
  ⟨z.links,fun j => chunkBits (z.blocks j),fun j => chunkSign (some false) (z.blocks j)⟩

private theorem history_elapsed (z : RawHistory r regs w e)
    (rows : ∀ j, EndpointRow M.program M.pub M.lib M.block M.limit M.cap
      (predecessor M.first z.frames j) (z.blocks j) (z.frames j)) (j : Fin r) :
    (predecessor M.first z.frames j).elapsed.val+1 = 1+blockOffset z.blocks j := by
  have hh := ((endpointRows_iff_pointwise ..).mpr rows).predecessor_elapsed j
  change _ = 0+blockOffset z.blocks j at hh
  omega

variable {M G lib pin team}
variable {extBits : Exterior R r link → Bool}

/-- Physical validity of a complete tuple is equivalent to being the exact spelling
of a native-equivalent history. The implication from a physical witness traverses
the real register wires from the public first frame. -/
theorem CheckedDictionary.checked_iff (dict : CheckedDictionary M G lib pin team extBits) (fuel : ℕ)
    (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock)
    (s : LocalScripts r (Edge r regs w e (w+1))) :
    FullyChecked M G lib pin team extBits s ↔ ∃ z : M.Histories, scripts z.val = s := by
  constructor
  · intro checked
    let row (j : Fin r) (f : Frame w regs) (es : List (TeamRAM.Event w)) (out : Frame w regs) :=
      EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
        sorted M.width M.sorter M.input s.links j f es ∧ s.bits j = chunkBits es ∧
        chunkSign (some false) es = s.sign j
    have found (j : Fin r) (f : Frame w regs) (input : Reads (edgeEquiv s.links).1 M.first j f) :
        ∃ es out, row j f es out ∧ Writes (edgeEquiv s.links).1 j out := by
      obtain ⟨es,out,h,frame,sort,bits,sign⟩ := (dict _ _ _ input ..).mp (checked j)
      exact ⟨es,out,⟨h,sort,bits,sign⟩,frame⟩
    obtain ⟨bs,ins,outs,frames,rows,last⟩ := collect _ _ row found
    obtain rfl : ins = predecessor M.first outs := (frameChecks_iff.mp frames).2
    let z : RawHistory r regs w e := ⟨bs,outs,s.links⟩
    have valid : M.EndpointChecks z := by
      refine ⟨fun j => (rows j).1,last,frames,?_⟩
      intro j
      apply (sorted_iff_global M.width M.sorter M.input s.links bs j _
        (history_elapsed M z (fun i => (rows i).1) j)).mp (rows j).2.1
    refine ⟨⟨z,(M.endpointChecks_iff_fuel z lib fuel hlib bound).mp valid⟩,?_⟩
    rcases s with ⟨links,bits,sign⟩
    exact congrArg₂ (LocalScripts.mk links) (funext fun j => (rows j).2.2.1.symm) (funext fun j => (rows j).2.2.2)
  · rintro ⟨z,rfl⟩ j
    have valid := (M.endpointChecks_iff_fuel z.val lib fuel hlib bound).mpr z.property
    obtain ⟨rows,last,frames,owners⟩ := valid
    let f := predecessor M.first z.val.frames j
    have frame := frame_conditions _ _ _ _ frames last j
    apply (dict z.val.links j f frame.1 ..).mpr
    exact ⟨z.val.blocks j,z.val.frames j,rows j,frame.2,
      (sorted_iff_global M.width M.sorter M.input z.val.links z.val.blocks j f (history_elapsed M z.val rows j)).mpr (owners j),
      rfl,rfl⟩

/-- The exact assignment and finite choice spelling form a bijection between checked
physical scripts and the semantic histories with canonical frame and sorting fields. -/
noncomputable def CheckedDictionary.scriptEquiv (dict : CheckedDictionary M G lib pin team extBits)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock) :
    M.Histories ≃ {s // FullyChecked M G lib pin team extBits s} := by
  let embed (z : M.Histories) : {s // FullyChecked M G lib pin team extBits s} :=
    ⟨scripts z.val,(dict.checked_iff fuel hlib bound _).mpr ⟨z,rfl⟩⟩
  apply Equiv.ofBijective embed
  constructor
  · intro x y he
    have same : scripts x.val = scripts y.val := congrArg Subtype.val he
    exact histories_unique_fuel M lib fuel hlib bound x y (congrArg LocalScripts.links same)
      (congrFun (congrArg LocalScripts.bits same))
  · intro s
    obtain ⟨z,h⟩ := (dict.checked_iff fuel hlib bound s.val).mp s.property
    exact ⟨z,Subtype.ext h⟩

/-- The native path has precisely one complete physically checked extension, even
when one of its local subroutines returns zero. -/
noncomputable def CheckedDictionary.physicalEquiv (dict : CheckedDictionary M G lib pin team extBits)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock) :
    {s // FullyChecked M G lib pin team extBits s} ≃ M.Paths :=
  (dict.scriptEquiv fuel hlib bound).symm.trans M.rawEquivNative

/-- The actual coefficient contributed by the local halts. -/
def LocalScripts.weight {E : Type*} (s : LocalScripts r E) : ℤ :=
  ∏ j, (TeamPrivateCall.sign (s.sign j)).value

/-- Every factor in the product of the physical site weights agrees with the native
execution, including an absorbed zero. -/
theorem CheckedDictionary.physicalEquiv_weight (dict : CheckedDictionary M G lib pin team extBits)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock)
    (s : {s // FullyChecked M G lib pin team extBits s}) :
    s.val.weight = pathWeight ((dict.physicalEquiv fuel hlib bound) s).val := by
  obtain ⟨z,rfl⟩ := (dict.scriptEquiv fuel hlib bound).surjective s
  simp only [physicalEquiv,Equiv.trans_apply,Equiv.symm_apply_apply]
  change (scripts z.val).weight = _
  exact (rawWeight_prod z.val).symm.trans (M.rawEquivNative_weight z)

/-- Pathwise uniqueness and equality of the native and physical weights, independently
of whether that weight survives the signed sum. -/
theorem CheckedDictionary.existsUnique_extension (dict : CheckedDictionary M G lib pin team extBits)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock)
    (p : M.Paths) :
    ∃! s : {s // FullyChecked M G lib pin team extBits s},
      (dict.physicalEquiv fuel hlib bound) s = p ∧ s.val.weight = pathWeight p.val := by
  let E := dict.physicalEquiv fuel hlib bound
  refine ⟨E.symm p,⟨E.apply_symm_apply p,?_⟩,fun s h => E.injective (h.1.trans (E.apply_symm_apply p).symm)⟩
  have eq := dict.physicalEquiv_weight fuel hlib bound (E.symm p)
  rw [show (dict.physicalEquiv fuel hlib bound) (E.symm p) = p from E.apply_symm_apply p] at eq
  exact eq

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketHeader
section
/-! # Loading the true fragment table bases from the extended evaluator controller -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open private indirect_eval from OAI.Fused.B0261x6

/-- The dynamic occupied row count is read after the sparse fragment emitter. The
other five words are the bases and cell count published by geometry. -/
structure Layout.Header (l : Layout) (frame ctl : ℕ) (mem : ℕ → ℕ) : Prop where
  pointer : mem (frame+92) = ctl
  quads : mem (ctl+28) = l.quads
  rows : mem (ctl+29) = l.rows
  cells : mem (ctl+30) = l.cells
  pairs : mem (ctl+31) = l.pairs
  triples : mem (ctl+32) = l.triples
  cursors : mem (ctl+33) = l.cursors

/-- Dereference the actual frame and controller using native public-operand and
word-load instructions. No input register contents are required. -/
def setup : Code := .block [readFrame 27 62 63 92,Cube.SharedRows.indirect 2 28,Cube.SharedRows.indirect 3 29,
  Cube.SharedRows.indirect 4 30,Cube.SharedRows.indirect 5 31,Cube.SharedRows.indirect 6 32,Cube.SharedRows.indirect 7 33]

theorem setup_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (frame ctl : ℕ) (addr : readings pub 0 = frame)
    (header : l.Header frame ctl (readings m)) (fr : frame+92 < 2^w) (cr : ctl+33 < 2^w) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.reg 0 = (s 0).val ∧ z.mem = readings m) := by
  obtain ⟨ptr,q,n,c,b,t,u⟩ := header
  have fs := readFrame_fixedSafe 27 92 (readings pub) (.ofWords s m) w (by rw [addr]; exact fr)
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,Cube.SharedRows.indirect,readFrame_fixedEval,NatState.ofWords,addr,ptr,addressOp,addressOpFits]
    exact ⟨fs,by omega⟩
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,readFrame_fixedEval,indirect_eval,
    NatState.ofWords,Layout.Ready,addr,ptr,q,n,c,b,t,u]
  rfl

end FragmentBucket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketProgram
section
/-! # The actual linear-time stable bucket program on the sparse input fragment stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open private outside_of_apart from OAI.Fused.B0248x2

/-- The same fixed evaluator code reads the real controller, constructs its cell
headers and writes every occupied input interval exactly once. -/
def program : Code := setup.seq (prefixProgram.seq scatter)

/-- Native postcondition of the three passes on the initialized physical memory. -/
structure Result (l : Layout) (tag : Fin l.rows → Fin l.cells) (p : Fin l.rows → Fin 3 → ℕ)
    (before z : NatState) : Prop where
  ready : l.Ready z
  root : z.reg 0 = before.reg 0
  starts : ∀ c : Fin l.cells, z.mem (l.pairs+2*c.val) = start tag c.val
  counts : ∀ c : Fin l.cells, z.mem (l.pairs+2*c.val+1) = count tag c
  cursors : ∀ c : Fin l.cells, z.mem (l.cursors+c.val) = start tag c.val + count tag c
  fields : ∀ i : Fin l.rows, ∀ j : Fin 3, z.mem (l.triples+3*(dest tag i).val+j.val) = p i j
  other : ∀ a, Outside l.pairs (2*l.cells) a → Outside l.triples (3*l.rows) a →
    Outside l.cursors l.cells a → z.mem a = before.mem a

/-- Reading a cell's contiguous output slice yields exactly its original
subsequence of triples, in the order supplied by the native fragment emitter. -/
theorem Result.stable {l : Layout} {tag : Fin l.rows → Fin l.cells} {p : Fin l.rows → Fin 3 → ℕ} {before z}
    (h : Result l tag p before z) (c : Fin l.cells) :
    (List.finRange (count tag c)).map (fun k => fun j : Fin 3 =>
      z.mem (l.triples+3*(start tag c.val+k.val)+j.val)) =
        ((List.finRange l.rows).filter (fun i => tag i = c)).map p := by
  rw [← stable_cell tag p c]
  apply List.map_congr_left
  intro k _
  funext j
  have hr := h.fields ((dest tag).symm (cellPos tag c k)) j
  rwa [Equiv.apply_symm_apply,cellPos_val] at hr

private theorem prefixInput {l : Layout} {tag : Fin l.rows → Fin l.cells} {p : Fin l.rows → Fin 3 → ℕ}
    {w : ℕ} {z before : NatState} (fit : l.Fits w) (h : l.PrefixReady tag before z)
    (input : l.Input tag p before.mem) : l.Input tag p z.mem := by
  have read (i : Fin l.rows) (j : ℕ) (hj : j < 4) :
      z.mem (l.quads+4*i.val+j) = before.mem (l.quads+4*i.val+j) := by
    have bound : 4*i.val+j < 4*l.rows := by have := i.isLt; omega
    rw [Nat.add_assoc]
    exact h.frame _ (outside_of_apart fit.qp bound) (outside_of_apart fit.qc bound)
  refine ⟨fun i => (read i 0 (by decide)).trans (input.cell i),fun i j => ?_⟩
  rw [Nat.add_assoc,read i (1+j.val) (by have := j.isLt; omega),← Nat.add_assoc]
  exact input.field i j

/-- The fully linked code has a constant cost per occupied fragment and per cell,
with no cost proportional to the logical input width or sparse address gaps. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (tag : Fin l.rows → Fin l.cells) (p : Fin l.rows → Fin 3 → ℕ) (frame ctl : ℕ)
    (fit : l.Fits w) (input : l.Input tag p (readings m)) (addr : readings pub 0 = frame)
    (hdr : l.Header frame ctl (readings m)) (fr : frame+92 < 2^w) (cr : ctl+33 < 2^w) :
    BoundedRun pub macros program s m (31+19*l.cells+38*l.rows) (Result l tag p (.ofWords s m)) := by
  have load := setup_run pub macros s m l frame ctl addr hdr fr cr
  have all := load.seq (Q:=Result l tag p (.ofWords s m)) (t:=(7+19*l.cells+13*l.rows)+(2+l.rows*(scatterStep.slots+1)))
    (fun b mb header => by
      obtain ⟨rd,root,mem⟩ := header
      change readings mb = readings m at mem
      have inp : l.Input tag p (readings mb) := mem ▸ input
      apply (prefixProgram_run l fit tag p pub macros b mb rd inp).seq
      intro c mc pf
      have pass := scatter_run tag p pub macros fit c mc pf.ready (prefixInput fit pf inp) pf.cursors
      apply pass.mono le_rfl
      rintro z ⟨endReady,endRoot,h⟩
      have keep (k : Fin l.cells) (offset : ℕ) (ho : offset < 2) :
          z.mem (l.pairs+2*k.val+offset) = readings mc (l.pairs+2*k.val+offset) := by
        have bound : 2*k.val+offset < 2*l.cells := by have := k.isLt; omega
        rw [Nat.add_assoc]
        exact h.other _ (outside_of_apart fit.pt bound) (outside_of_apart fit.pc bound)
      refine ⟨endReady,endRoot.trans (pf.root.trans root),?_,?_,?_,fun i => h.written i i.isLt,?_⟩
      · intro k
        have base := pf.starts k
        change readings mc (l.startAddr k.val) = _ at base
        rw [Layout.startAddr,← two_mul] at base
        exact (keep k 0 (by decide)).trans base
      · intro k
        have b := pf.counts k
        change readings mc (l.countAddr k.val) = _ at b
        rw [Layout.countAddr,← two_mul] at b
        exact (keep k 1 (by decide)).trans b
      · intro k
        rw [h.cursor,prior_end]
      · intro a pa ta ca
        exact (h.other a ta ca).trans ((pf.frame a pa ca).trans (congrFun mem a)))
  apply all.mono _ (fun _ h => h)
  change 22+((7+19*l.cells+13*l.rows)+(2+l.rows*(24+1))) ≤ _
  omega

/-- All passes are ordinary deterministic native instructions and reach the
enclosing evaluator's continuation. -/
theorem program_control : program.deterministic = true ∧ program.withoutAccept = true := by decide

/-- Every chronological step is positive and consumes no private choice bit. -/
theorem program_unsigned : program.unsigned = true := by decide

end FragmentBucket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketWordImage
section
/-! # Every memory word after the stable fragment bucket

The bucket program writes two header words per cell, three fragment fields
per sorted row, and a cursor per cell. This gives a single computed RAM image
for the following task builder, including the words outside all three tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA

variable (l : Layout) (tag : Fin l.rows → Fin l.cells) (fields : Fin l.rows → Fin 3 → ℕ)

/-- Complete physical output of the stable bucket, as a function of the input
memory, the directed owner tags and the three actual fragment fields. -/
def Layout.wordImage (before : ℕ → ℕ) (a : ℕ) : ℕ :=
  if h : l.pairs ≤ a ∧ a < l.pairs+2*l.cells then
    let c : Fin l.cells := ⟨(a-l.pairs)/2,by omega⟩
    if (a-l.pairs)%2=0 then start tag c.val else count tag c
  else if h : l.triples ≤ a ∧ a < l.triples+3*l.rows then
    let i : Fin l.rows := ⟨(a-l.triples)/3,by omega⟩
    let j : Fin 3 := ⟨(a-l.triples)%3,Nat.mod_lt _ (by decide)⟩
    fields ((dest tag).symm i) j
  else if h : l.cursors ≤ a ∧ a < l.cursors+l.cells then
    let c : Fin l.cells := ⟨a-l.cursors,by omega⟩
    start tag c.val + count tag c
  else before a

/-- The native bucket result fixes the complete word memory used by all
subsequent stages, including when either of the output tables is empty. -/
theorem Result.memory {before after : NatState} (result : Result l tag fields before after) :
    after.mem = l.wordImage tag fields before.mem := by
  funext a
  unfold Layout.wordImage
  split
  · rename_i h
    let c : Fin l.cells := ⟨(a-l.pairs)/2,by omega⟩
    split
    · rename_i even
      have pos : l.pairs+2*c.val=a := by dsimp [c]; omega
      exact (congrArg after.mem pos.symm).trans (result.starts c)
    · rename_i odd
      have pos : l.pairs+2*c.val+1=a := by dsimp [c]; omega
      exact (congrArg after.mem pos.symm).trans (result.counts c)
  · rename_i noHeader
    split
    · rename_i h
      let i : Fin l.rows := ⟨(a-l.triples)/3,by omega⟩
      let j : Fin 3 := ⟨(a-l.triples)%3,Nat.mod_lt _ (by decide)⟩
      have word := result.fields ((dest tag).symm i) j
      rw [Equiv.apply_symm_apply] at word
      have pos : l.triples+3*i.val+j.val=a := by dsimp [i,j]; omega
      exact (congrArg after.mem pos.symm).trans word
    · rename_i noTriple
      split
      · rename_i h
        let c : Fin l.cells := ⟨a-l.cursors,by omega⟩
        have pos : l.cursors+c.val=a := by dsimp [c]; omega
        exact (congrArg after.mem pos.symm).trans (result.cursors c)
      · rename_i noCursor
        apply result.other
        all_goals unfold Outside; omega

end FragmentBucket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterSetup
section
/-! # Loading the cell-cable scatter from the executing team's shared frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open private indirect_eval from OAI.Fused.B0261x6

/-- Input words read by the scatter. The last two fields are reached through the
pointer in frame word 63. Word zero identifies the team in the routing ABI. -/
structure Layout.Frame (l : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Team that executes the scatter. -/
  team : mem l.frame = l.team
  /-- Public cable directory and row count. -/
  cables : mem (l.frame+6) = l.cables ∧ mem (l.frame+7) = l.count
  /-- Cell labels, alphabet size and within-bin ordinals. -/
  labels : mem (l.frame+48) = l.labels ∧ mem (l.frame+56) = l.alphabet ∧ mem (l.frame+58) = l.ordinals
  /-- Owner and bank directory, and relative bit offsets. -/
  cells : mem (l.frame+72) = l.cells ∧ mem (l.frame+87) = l.relative
  /-- Pair metadata and singleton bank. -/
  pairs : mem (l.frame+91) = l.pairs ∧ mem (l.frame+88) = l.singles
  /-- Per-block width, packet-bank stride and selector prefix width. -/
  widths : mem (l.frame+61) = l.bc ∧ mem (l.frame+93) = l.bankWidth ∧ mem (l.frame+94) = l.selectorWidth
  /-- Packet bit-bank base and block count in the declaration header. -/
  declaration : mem (mem (l.frame+63)+8) = l.packets ∧ mem (mem (l.frame+63)+7) = l.blocks

/-- Decode the actual shared-memory frame used by the executing team. -/
def Layout.fromFrame (frame : ℕ) (mem : ℕ → ℕ) : Layout where
  frame := frame
  cables := mem (frame+6)
  count := mem (frame+7)
  labels := mem (frame+48)
  alphabet := mem (frame+56)
  ordinals := mem (frame+58)
  cells := mem (frame+72)
  relative := mem (frame+87)
  pairs := mem (frame+91)
  singles := mem (frame+88)
  packets := mem (mem (frame+63)+8)
  blocks := mem (mem (frame+63)+7)
  bc := mem (frame+61)
  bankWidth := mem (frame+93)
  selectorWidth := mem (frame+94)
  team := mem frame

/-- The decoded layout satisfies the scatter's frame specification for any memory image. -/
theorem Layout.fromFrame_frame (frame : ℕ) (mem : ℕ → ℕ) :
    (Layout.fromFrame frame mem).Frame mem :=
  ⟨rfl,⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩

/-- Set the four arithmetic constants, load the thirteen direct frame fields and
read the two declaration fields before reusing register 27 for the bank stride. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 2, .constant 3 3,
  readFrame 4 62 63 6, readFrame 5 62 63 7, readFrame 6 62 63 48,
  readFrame 7 62 63 56, readFrame 8 62 63 58, readFrame 9 62 63 72,
  readFrame 10 62 63 87, readFrame 11 62 63 91, readFrame 12 62 63 88,
  readFrame 27 62 63 63, SharedRows.indirect 24 8, SharedRows.indirect 25 7,
  readFrame 26 62 63 61, readFrame 27 62 63 93, readFrame 28 62 63 94, readFrame 29 62 63 0]

/-- The native scatter setup has constant cost. -/
theorem setup_slots : setup.slots = 66 := by decide

set_option maxHeartbeats 2000000 in
/-- From any initial register bank, obtain every persistent scatter register and
leave the entire memory image intact. Only the two header extents must fit. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (hf : readings pub 0 = l.frame)
    (fields : l.Frame (readings m)) (frameFit : l.frame+94 < 2^w)
    (headerFit : readings m (l.frame+63)+8 < 2^w) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  obtain ⟨ht,⟨hc,hn⟩,⟨hl,ha,ho⟩,⟨hb,hr⟩,⟨hp,hs⟩,⟨hbc,hbw,hsw⟩,⟨hpk,hbl⟩⟩ := fields
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 94) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [hf]; omega)
  have hw : w ≠ 0 := by rintro rfl; norm_num at frameFit
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup, Code.block, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly,
      Code.evalNat, readFrame_fixedEval, SharedRows.indirect, NatState.ofWords, hf, addressOpFits, addressOp,
      hw, fs]
    omega
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro z rfl
  constructor
  · intro j hj
    rcases j with ⟨j,hj'⟩
    change j ≤ 12 ∨ 24 ≤ j ∧ j ≤ 29 at hj
    rcases hj with h | ⟨h,h'⟩ <;> interval_cases j <;>
      simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,readFrame_fixedEval,
        indirect_eval,NatState.ofWords,hf,ht,hc,hn,hl,ha,ho,hb,hr,hp,hs,hbc,hbw,hsw,hpk,hbl,Layout.regValue]
  · simp [setup, Code.block, Code.fixedEval, readFrame_fixedEval, indirect_eval, NatState.ofWords]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end
