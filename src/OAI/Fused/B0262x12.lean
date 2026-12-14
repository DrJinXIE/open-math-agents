-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.TeamContractionSpelling
import OAI.Computability.BorderVNP.TeamSiteTraversalSort

-- SOURCE OAI.Computability.BorderVNP.TeamContractionSiteEquiv
section
/-! # Signed reindexing from actual finite site leaves to checked native executions

The branch scripts, raw links and accumulator signs determine the finite-site witness.
When the endpoint replay produces a unique checked history for those spellings, this
identification composes with the native RAM history equivalence, preserving signs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency TeamContraction.Wires TeamSite TeamSiteEvents
open scoped BigOperators Classical

variable {R teams t d link inner n p regs pub a e w m g : ℕ} {Q Γ : Type}
variable {M : Setup teams w p regs pub a e} {lib : Fin a → Macro Q Γ m g}
variable {G : Wiring R teams t d link inner n (Edge teams regs w e (w+1))}
variable {pin : Fin d → Bool} {ext : Exterior R teams link → Bool} {team : Fin (R+1)}

/-- The verified physical parsing and the checked row reconstruction supply these two
directions. Their common relation contains the exact machine input bits and sign, so
finite terminal paths are never counted by a guessed multiplicity. -/
structure SpellingBijection (M : Setup teams w p regs pub a e) (G : Wiring R teams t d link inner n (Edge teams regs w e (w+1)))
    (lib : Fin a → Macro Q Γ m g) (pin : Fin d → Bool) (ext : Exterior R teams link → Bool) (team : Fin (R+1)) : Prop where
  /-- Each actual collection of successful processor scripts recovers one native history. -/
  sound : ∀ s : SiteWitness G M.program lib pin ext team, ∃! z : M.Histories, Spells z.val s
  /-- Each nonzero history runs its exact script successfully on every real processor. -/
  complete : ∀ z : M.NonzeroHistories, ∃ s : SiteWitness G M.program lib pin ext team, Spells z.val.val s

variable (b : SpellingBijection M G lib pin ext team)

/-- The explicit bijection from physical finite scripts and shared bits to nonzero
checked histories. It retains the original links, private choices and endpoint sign. -/
noncomputable def SpellingBijection.rawEquiv : SiteWitness G M.program lib pin ext team ≃ M.NonzeroHistories where
  toFun s := ⟨(b.sound s).choose, ((b.sound s).choose_spec.1.weight ▸ siteWeight_ne_zero s)⟩
  invFun z := (b.complete z).choose
  left_inv s := (b.complete _).choose_spec.physical_unique (b.sound s).choose_spec.1
  right_inv z := Subtype.ext (((b.sound _).choose_spec.2 _ (b.complete z).choose_spec).symm)

/-- Every bit and sign agree pointwise under the physical-to-raw identification. -/
theorem SpellingBijection.spells_equiv (s : SiteWitness G M.program lib pin ext team) :
    Spells (b.rawEquiv s).val.val s := (b.sound s).choose_spec.1

/-- Physical accepted witnesses correspond to genuine nonzero RAM paths on the entire
shared mutable memory, with their complete native tapes and original word bounds. -/
noncomputable def SpellingBijection.nativeEquiv :
    SiteWitness G M.program lib pin ext team ≃ NonzeroPath M.machine M.limit.val M.cap.val M.privateClock :=
  b.rawEquiv.trans M.nonzeroEquiv

/-- Physical terminal weights agree pointwise with the product of signs on actual RAM instructions. -/
theorem SpellingBijection.native_weight (s : SiteWitness G M.program lib pin ext team) :
    siteWeight s = pathWeight (b.nativeEquiv s).val.val :=
  (b.spells_equiv s).weight.trans (M.rawEquivNative_weight (b.rawEquiv s).val)

include b in
/-- Reindexing the actual finite integer sum along the proved path equivalence preserves
the full native signed RAM value, including the harmless zero contributions. -/
theorem SpellingBijection.sum_eq_native :
    (∑ s : SiteWitness G M.program lib pin ext team, siteWeight s) =
      nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  let := Fintype.ofFinite (NativePath M.machine M.limit.val M.cap.val M.privateClock)
  rw [nativeValue_nonzero]
  apply Finset.sum_equiv b.nativeEquiv (by simp)
  intro s _
  exact b.native_weight s

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamContractionPhysical
section
/-! # From the actual row replay dictionary to the whole signed team

The real register wires are traversed in processor order. Their typed states fix the
timestamps used by each local emitted sorting row. All the validated rows together
recover a unique native execution on the original shared memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency TeamContraction.Wires TeamSite TeamSiteEvents TeamTapeHandoff TeamSiteTraversal
open scoped Classical

variable {R teams t d link inner n p regs pub a e w m g : ℕ} {Q Γ : Type}
variable (M : Setup teams w p regs pub a e) (G : Wiring R teams t d link inner n (Edge teams regs w e (w+1)))
    (lib : Fin a → Macro Q Γ m g) (pin : Fin d → Bool) (ext : Exterior R teams link → Bool) (team : Fin (R+1))

/-- The single-site dictionary on the true physical assignment. It is tested only for
a canonical predecessor already present on the incident wires, exactly as at startup. -/
def RowDictionary : Prop :=
  ∀ links j incoming, Reads (edgeEquiv links).1 M.first j incoming → ∀ (bits : List Bool) (neg : Bool),
    (bits,neg) ∈ physicalLeaves G Layout.input (Processor.code M.program lib) Processor.negative Processor.start
      36 pin ext links team j ↔
    ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap incoming es out ∧
      Writes (edgeEquiv links).1 j out ∧ sorted M.width M.sorter M.input links j incoming es ∧
      bits = chunkBits es ∧ chunkSign (some false) es = some neg

private theorem elapsed {blocks : Fin teams → List (TeamRAM.Event w)} {outs : Fin teams → Frame w regs}
    (row : ∀ j, EndpointRow M.program M.pub M.lib M.block M.limit M.cap (predecessor M.first outs j) (blocks j) (outs j))
    (j : Fin teams) : (predecessor M.first outs j).elapsed.val+1 = 1+blockOffset blocks j := by
  have rows := (endpointRows_iff_pointwise ..).mpr row
  have eq := rows.predecessor_elapsed j
  change (predecessor M.first outs j).elapsed.val = 0+blockOffset blocks j at eq
  omega

variable {M G lib pin ext team}

/-- Recover a complete checked history from any collection of actual local leaves on
one shared assignment. Replaying the exact finite branch bits makes this history unique. -/
theorem RowDictionary.history (localLaw : RowDictionary M G lib pin ext team)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (clock : max 1 (fuel-1) ≤ M.privateClock)
    (s : SiteWitness G M.program lib pin ext team) : ∃! z : M.Histories, Spells z.val s := by
  let R' (j : Fin teams) (f : Frame w regs) (es : List (TeamRAM.Event w)) (out : Frame w regs) :=
    EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
    sorted M.width M.sorter M.input s.1 j f es ∧ chunkBits es = (s.2 j).val.1 ∧
      chunkSign (some false) es = some (s.2 j).val.2
  have find (j : Fin teams) (f : Frame w regs) (input : Reads (edgeEquiv s.1).1 M.first j f) :
      ∃ es out, R' j f es out ∧ Writes (edgeEquiv s.1).1 j out := by
    obtain ⟨es,out,row,guard,sort,bs,sign⟩ :=
      (localLaw s.1 j f input (s.2 j).val.1 (s.2 j).val.2).mp (s.2 j).property
    exact ⟨es,out,⟨row,sort,bs.symm,sign⟩,guard⟩
  obtain ⟨bs,input,out,frames,rows,last⟩ := collect (edgeEquiv s.1).1 M.first R' find
  obtain rfl : input = predecessor M.first out := (frameChecks_iff.mp frames).2
  let z : RawHistory teams regs w e := ⟨bs,out,s.1⟩
  have checks : M.EndpointChecks z := by
    refine ⟨fun j => (rows j).1,last,frames,?_⟩
    intro j
    exact (sorted_iff_global M.width M.sorter M.input s.1 bs j (predecessor M.first out j)
      (elapsed M (fun j => (rows j).1) j)).mp (rows j).2.1
  let hist : M.Histories := ⟨z,(M.endpointChecks_iff_fuel z lib fuel hlib clock).mp checks⟩
  have spelled : Spells hist.val s := ⟨rfl,fun j => (rows j).2.2.1,fun j => (rows j).2.2.2⟩
  refine ⟨hist,spelled,?_⟩
  intro other hother
  exact histories_unique_fuel M lib fuel hlib clock other hist (hother.links.symm.trans spelled.links)
    (fun j => (hother.bits j).trans (spelled.bits j).symm)

/-- Conversely, each nonzero genuine checked history contributes its prescribed raw
links, sign and script to the actual leaf set on every real processor. -/
theorem RowDictionary.witness (localLaw : RowDictionary M G lib pin ext team)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (clock : max 1 (fuel-1) ≤ M.privateClock)
    (z : M.NonzeroHistories) : ∃ s : SiteWitness G M.program lib pin ext team, Spells z.val.val s := by
  apply (spells_exists_iff z.val.val z.property).mpr
  have checks := (M.endpointChecks_iff_fuel z.val.val lib fuel hlib clock).mpr z.val.property
  obtain ⟨rows,last,frames,owners⟩ := checks
  intro j
  let f := predecessor M.first z.val.val.frames j
  have both := frame_conditions (edgeEquiv z.val.val.links).1 M.first _ _ frames last j
  apply (localLaw _ j f both.1 ..).mpr
  refine ⟨_,_,rows j,both.2,(sorted_iff_global M.width M.sorter M.input _ _ j f (elapsed M rows j)).mpr (owners j),rfl,?_⟩
  have good := (rawWeight_ne_zero_iff z.val.val).mp z.property j
  cases eq : chunkSign (some false) (z.val.val.blocks j) with
  | none => simp [eq] at good
  | some b => rfl

/-- The actual local replay dictionary suffices for the global signed identification.
The native shared-memory execution, scheduler and link uniqueness all follow from
the physical endpoint, frame and sorter checks. -/
theorem RowDictionary.bijection (localLaw : RowDictionary M G lib pin ext team)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (clock : max 1 (fuel-1) ≤ M.privateClock) :
    SpellingBijection M G lib pin ext team :=
  ⟨localLaw.history fuel hlib clock,localLaw.witness fuel hlib clock⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end
