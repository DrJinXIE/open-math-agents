-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0013
import OAI.Computability.BorderVNP.CubePhysicalAlignedClaims
import OAI.Fused.W0019
import OAI.Fused.W0021
import OAI.Fused.B0392x3
import OAI.Fused.W0010
import OAI.Fused.W0014b
import OAI.Fused.B0374x0
import OAI.Fused.W0016
import OAI.Fused.B0346
import OAI.Fused.W0017
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryCatalog
import OAI.Computability.BorderVNP.PackedHistoryNamedState
import OAI.Fused.W0002

-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockWindows
section
/-! # One set of integer phase windows shared by all evaluating histories

Rounding the uniform public and local scales before selecting a geometry
history allows the pre-call and post-call maxima to be reached on different
private choices. The resulting sum still fits the physical global clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open TeamScales Filter

/-- History-independent integer windows at the exact points used by the
signed body. The two uses of the batch-sized residue allowance bound the
rectangular tally work and the lead reader independently. -/
def uniformWindows (r R X P L K fixed F H : ℕ) : PhaseCharges :=
  ⟨2048*(X+(R+1)^3+2*P+r+1),
    4096*P+K*L,
    (8192+fixed)*P+(1400001000+2*F)*L,
    65*P+(64+2*F+128*H)*L+r,r⟩

/-- All five finite phase allowances of any one physical layout fit the
same five integer windows. The hypotheses bound the inputs, loops and
physical field counts and apply unchanged on other accepted layouts. -/
theorem phaseCharges_le_uniform {r R X P L K fixed F H : ℕ}
    {core geometry V entries cells bundles output desc decl cables U w words powers rectangle reader : ℕ}
    (publicPos : 1 ≤ P) (coreFit : core ≤ 2048*(X+(R+1)^3+2*P+r+1))
    (geometryFit : geometry ≤ P) (reserve : R*V ≤ P) (privateRows : entries ≤ R*V)
    (cellFit : cells ≤ output) (bundlesFit : bundles ≤ output) (outFit : output ≤ P)
    (descFit : desc ≤ P) (declFit : decl ≤ K*L) (cableFit : 82*cables ≤ 4*P)
    (cubeFit : U ≤ 2*L) (wordFit : (w+1)*words ≤ P) (exteriorFit : (w+1)*X ≤ 2*L)
    (powerFit : powers ≤ L) (rectFit : rectangle ≤ r) (readerFit : reader ≤ r) :
    let c := phaseCharges core geometry fixed R V entries cells bundles desc decl cables U F H w words powers X rectangle reader
    let u := uniformWindows r R X P L K fixed F H
    c.core ≤ u.core ∧ c.before ≤ u.before ∧ c.argumentsCalls ≤ u.argumentsCalls ∧ c.finish ≤ u.finish ∧ c.reader ≤ u.reader := by
  dsimp only [phaseCharges,uniformWindows]
  have h := directoryWork_le privateRows cellFit bundlesFit
  have split : directoryWork R V entries cells bundles =
      beforeDirectory R V entries+argumentDirectory cells bundles := by
    unfold directoryWork beforeDirectory argumentDirectory
    omega
  rw [split] at h
  have dir : beforeDirectory R V entries+argumentDirectory cells bundles ≤ 3072*P := by omega
  have base : words ≤ P := (show words ≤ (w+1)*words from Nat.le_mul_of_pos_left _ (by omega)).trans wordFit
  have const := Nat.le_mul_of_pos_right fixed publicPos
  have f := Nat.mul_le_mul_left F cubeFit
  have h' := Nat.mul_le_mul_left H cubeFit
  have ff : F*(2*L) = 2*F*L := by ring
  have hh : H*(2*L) = 2*H*L := by ring
  rw [ff] at f
  rw [hh] at h'
  unfold cellWork
  simp only [Nat.add_mul,Nat.mul_assoc,one_mul] at wordFit exteriorFit f h' ⊢
  omega

/-- The exact rounded windows precede the geometry, choice tape, and
per-cell inputs. Their sum fits the single tick bound uniformly in the
allowed batch and team counts. -/
theorem eventually_uniformWindows (a D K fixed F H : ℕ) (ha : 1 ≤ a) {α ξ : ℝ}
    (hα : 0 ≤ α) (small : α*a < 1/10^6) (hξ : 0 < ξ) (hξ' : ξ < 1/25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r → 1 ≤ R →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) →
      let c := uniformWindows r R (exterior ξ r n) ⌈publicWork a α r n R⌉₊
        ⌈localWork a D α ξ r n R⌉₊ K fixed F H
      c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ ticks ξ r n := by
  obtain ⟨ω,hω,h⟩ := eventually_mixedClock a D ha hα small hξ hξ'
  let C : ℝ := 3000000000+2*K+2*fixed+8*F+256*H
  refine ⟨ω,hω,?_⟩
  filter_upwards [h 4 C (by norm_num) (by dsimp [C]; positivity),eventually_ge_atTop 1] with n clock hn
  intro r R hr hR batch teams c
  let P := publicWork a α r n R
  let L := localWork a D α ξ r n R
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have rP : (r:ℝ) ≤ P := by
    have b := mul_le_mul_of_nonneg_left (Real.one_le_rpow npos (by norm_num : 0≤(19/20:ℝ))) (Nat.cast_nonneg r)
    rw [mul_one] at b
    dsimp [P,publicWork]; linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  have oneP := rpos.trans rP
  have oneL : 1 ≤ L := by
    have table := one_le_pow₀ (n:=10) (show 1 ≤ (Routing.labelCount a α n:ℝ)+R by
      linarith [Nat.cast_nonneg (α:=ℝ) (Routing.labelCount a α n)])
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) (exterior ξ r n)])
      (one_le_pow₀ (by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1))
  have ceil (x : ℝ) (hx : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x := by
    have b := Nat.ceil_lt_add_one (zero_le_one.trans hx); linarith
  have pcap := ceil P oneP
  have lcap := ceil L oneL
  let pC : ℝ := 4096+8192+fixed+65
  let lC : ℝ := K+(1400001000+2*F)+(64+2*F+128*H)
  have pc := mul_le_mul_of_nonneg_left pcap (show 0 ≤ pC by dsimp [pC]; positivity)
  have lc := mul_le_mul_of_nonneg_left lcap (show 0 ≤ lC by dsimp [lC]; positivity)
  apply clock r R (2*⌈P⌉₊) c.core _ hr hR batch teams (by rfl)
  · change ((2*⌈P⌉₊:ℕ):ℝ) ≤ 4*P
    push_cast; linarith
  · push_cast
    change (c.core+c.before+c.argumentsCalls+c.finish+c.reader:ℝ) ≤ c.core+C*(P+L)
    have shape : (c.before+c.argumentsCalls+c.finish+c.reader:ℝ) =
        pC*(⌈P⌉₊:ℝ)+lC*(⌈L⌉₊:ℝ)+2*r := by
      dsimp [c,uniformWindows,P,L,pC,lC]; push_cast; ring
    have pCoeff : 2*pC+2 ≤ C := by dsimp [pC,C]; linarith [Nat.cast_nonneg (α:=ℝ) K,Nat.cast_nonneg (α:=ℝ) F,Nat.cast_nonneg (α:=ℝ) H]
    have lCoeff : 2*lC ≤ C := by dsimp [lC,C]; linarith [Nat.cast_nonneg (α:=ℝ) fixed]
    have pMax := mul_le_mul_of_nonneg_right pCoeff (zero_le_one.trans oneP)
    have lMax := mul_le_mul_of_nonneg_right lCoeff (zero_le_one.trans oneL)
    linarith only [shape,pc,lc,rP,pMax,lMax]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockSourceWindows
section
/-! # Actual source layouts inside the common integer phase windows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube TeamScales Filter VPVNP CellPacketGeometry

private theorem nat_le_ceiling {j : ℕ} {x : ℝ} (h : (j:ℝ) ≤ x) : j ≤ ⌈x⌉₊ :=
  (Nat.cast_le (α:=ℝ)).mp (h.trans (Nat.le_ceil x))

private theorem nat_le_multiple_ceiling {j K : ℕ} {x : ℝ} (h : (j:ℝ) ≤ K*x) : j ≤ K*⌈x⌉₊ := by
  have b := h.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil x) (Nat.cast_nonneg K))
  exact_mod_cast b

/-- Compare all five actual phase charges with the length-only windows. The
public subtotal words and output rows are measured separately, so this also
covers the signed scanner's sparse report payload. -/
theorem eventually_measuredSourceWindows {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (hξ : ξ ≤ 1)
    (a D bits B C fixed F H : ℕ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hD : 1 ≤ D) (G K : ℕ) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V z w words k u o b entries cells bundles core powers rectangle reader : ℕ)
      (l : LabelIndex.Layout) (m : ℕ → ℕ) (g : GroupWeights.Layout) (t : TeamNative.Layout) (header : HeaderDecode.Layout),
      let M := max (G^epochs τ n) (teams α τ K n)
      let Z := Routing.labelCount a α n
      let X := exterior ξ r n
      let P := publicWork a α r n R
      let L := localWork a D α ξ r n R
      let geo := GeometryAdviceRate.ticks k u o b w
      let source := phaseCharges core geo fixed R V entries cells bundles (descriptorTicks l m z a g t)
        (declarationTicks header (a-1) bits) l.cableCount (Z^2+X+1) F H w words powers X rectangle reader
      let windows := uniformWindows r R X ⌈P⌉₊ ⌈L⌉₊ (512*(a+bits+1)) fixed F H
      1 ≤ r → 1 ≤ R → R ≤ M → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1) → l.labels=Z → l.labels=z+1 →
      g.cells=l.cells → t.groups=g.groups → t.r+1 ≤ g.groups → g.groups ≤ l.labels →
      header.d=g.groups → header.a=a → header.cw ≤ w → header.rw ≤ w → w ≤ logWidth r n^D →
      (w+1)*words ≤ ⌈P⌉₊ → o ≤ ⌈P⌉₊ → (geo:ℝ) ≤ P →
      entries ≤ R*V → cells ≤ o → bundles ≤ o → powers ≤ r*logWidth r n → rectangle+reader ≤ r →
      core ≤ 2048*(X+(R+1)^3+(l.deliveryCount+g.groups.choose 2)+r+1) →
      source.core ≤ windows.core ∧ source.before ≤ windows.before ∧ source.argumentsCalls ≤ windows.argumentsCalls ∧
        source.finish ≤ windows.finish ∧ source.reader ≤ windows.reader := by
  filter_upwards [eventually_scheduleTicks (ξ:=ξ) hα a bits B C D small,
    MeanChoice.eventually_scanEnvelope hα a small 1 C,eventually_ge_atTop 1] with n rate grid hn
  intro r R V z w words k u o b entries cells bundles core powers rectangle reader l m g t header M Z X P L geo source windows
    hr hR RM Vcap rows ZZ hz cellsN groups team groupCount dEq axes cw rw word wordCharge out geom privateRows cellFit bundlesFit
    slots both coreCap
  have MCap := LabelIndex.multiplicity_le hn hτ alphaCap hG hK growth fan
  obtain ⟨desc,decl⟩ := rate r R V M z w l m g t header hr hR Vcap MCap rows ZZ hz cellsN groups team groupCount dEq axes cw rw word
  have descP := nat_le_ceiling desc
  change descriptorTicks l m z a g t ≤ ⌈P⌉₊ at descP
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have baseP : (r:ℝ)*(n:ℝ)^(19/20:ℝ) ≤ P := le_add_of_nonneg_right (by positivity)
  have oneP : 1 ≤ ⌈P⌉₊ := by
    apply nat_le_ceiling
    rw [Nat.cast_one]
    exact (one_le_mul_of_one_le_of_one_le rpos (Real.one_le_rpow npos (by norm_num : 0≤(19/20:ℝ)))).trans baseP
  have rv : R*V ≤ MeanChoice.scanEnvelope 1 V M Z := by
    have h := Nat.mul_le_mul (RM.trans (Nat.le_succ M)) (Nat.le_succ V)
    simp only [MeanChoice.scanEnvelope,one_mul]
    rw [Nat.mul_comm (V+1)]
    exact h.trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.zero_lt_succ _) _))
  have rvP := nat_le_ceiling (((Nat.cast_le (α:=ℝ)).mpr rv).trans ((grid r V M hr Vcap MCap).le.trans
    (by norm_num1; exact baseP)))
  have gP := nat_le_ceiling geom
  have tableP : l.labels^2 ≤ ⌈P⌉₊ := by
    have a₀ : (Z:ℝ) ≤ (Z:ℝ)+R := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have a₁ := (pow_le_pow_left₀ (Nat.cast_nonneg _) a₀ 2).trans
      (pow_le_pow_right₀ (show 1≤(Z:ℝ)+R by linarith [Nat.cast_nonneg (α:=ℝ) Z]) (by decide : 2≤10))
    rw [ZZ]
    apply nat_le_ceiling
    push_cast
    exact a₁.trans (le_add_of_nonneg_left (by positivity))
  have data : l.deliveryCount ≤ descriptorTicks l m z a g t := by
    unfold descriptorTicks; change _ ≤ _+(41+l.deliveryCount*43+5)+_; omega
  have shared : g.groups.choose 2 ≤ l.labels^2 := by
    rw [Nat.choose_two_right,pow_two]
    exact (Nat.div_le_self ..).trans (Nat.mul_le_mul groupCount ((Nat.sub_le ..).trans groupCount))
  have capCore : core ≤ 2048*(X+(R+1)^3+2*⌈P⌉₊+r+1) := by
    have dat := data.trans descP
    have sh := shared.trans tableP
    omega
  have cU : Z^2+X+1 ≤ 2*⌈L⌉₊ := by
    apply nat_le_multiple_ceiling
    push_cast
    exact cubeUnits_le_localWork (a:=a) (D:=D) (α:=α) (ξ:=ξ) hn hr hR
  let Q := logWidth r n^D
  have qw : 1 ≤ Q := Nat.one_le_pow _ _ (GeometryAdviceRate.indexWidths hr hn).1
  have XQ : X*Q ≤ ⌈L⌉₊ := by
    apply nat_le_ceiling
    dsimp only [Q,L,localWork,X]
    push_cast
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have xword : (w+1)*X ≤ 2*⌈L⌉₊ := by
    have bound : w+1 ≤ 2*Q := by change w ≤ Q at word; omega
    calc
      _ ≤ (2*Q)*X := Nat.mul_le_mul_right _ bound
      _ = 2*(X*Q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 XQ
  have logQ : logWidth r n ≤ Q := by
    simpa only [pow_one] using Nat.pow_le_pow_right (GeometryAdviceRate.indexWidths hr hn).1 hD
  have rX : r ≤ X := Nat.le_mul_of_pos_right _ (Nat.le_floor (by simpa using Real.one_le_rpow npos (sub_nonneg.mpr hξ)))
  exact phaseCharges_le_uniform oneP capCore gP rvP privateRows cellFit bundlesFit out descP
    (nat_le_multiple_ceiling decl) ((cableSweep_le ..).trans (Nat.mul_le_mul_left 4 descP)) cU wordCharge
    xword (slots.trans ((Nat.mul_le_mul rX logQ).trans XQ)) (by omega) (by omega)

/-- Convert the physical source scales into the five length-only windows,
including history-dependent widths, counts and allocations. The cost of
the live geometry interpreter is supplied by its gate/bit complexity
theorem and may include output columns beyond the two typed sections. -/
theorem eventually_sourceWindows {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (hξ : ξ ≤ 1)
    (a D bits B C fixed F H : ℕ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hD : 1 ≤ D) (G K : ℕ) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V z w p d k u o b entries cells bundles core powers rectangle reader : ℕ)
      (l : LabelIndex.Layout) (m : ℕ → ℕ) (g : GroupWeights.Layout) (t : TeamNative.Layout) (header : HeaderDecode.Layout),
      let M := max (G^epochs τ n) (teams α τ K n)
      let Z := Routing.labelCount a α n
      let X := exterior ξ r n
      let P := publicWork a α r n R
      let L := localWork a D α ξ r n R
      let geo := GeometryAdviceRate.ticks k u o b w
      let source := phaseCharges core geo fixed R V entries cells bundles (descriptorTicks l m z a g t)
        (declarationTicks header (a-1) bits) l.cableCount (Z^2+X+1) F H w (2^p+2^d) powers X rectangle reader
      let windows := uniformWindows r R X ⌈P⌉₊ ⌈L⌉₊ (512*(a+bits+1)) fixed F H
      1 ≤ r → 1 ≤ R → R ≤ M → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1) → l.labels=Z → l.labels=z+1 →
      g.cells=l.cells → t.groups=g.groups → t.r+1 ≤ g.groups → g.groups ≤ l.labels →
      header.d=g.groups → header.a=a → header.cw ≤ w → header.rw ≤ w → w ≤ logWidth r n^D →
      1 ≤ w → 1 ≤ b → Total p d ≤ o → (geo:ℝ) ≤ P →
      entries ≤ R*V → cells ≤ o → bundles ≤ o → powers ≤ r*logWidth r n → rectangle+reader ≤ r →
      core ≤ 2048*(X+(R+1)^3+(l.deliveryCount+g.groups.choose 2)+r+1) →
      source.core ≤ windows.core ∧ source.before ≤ windows.before ∧ source.argumentsCalls ≤ windows.argumentsCalls ∧
        source.finish ≤ windows.finish ∧ source.reader ≤ windows.reader := by
  filter_upwards [eventually_measuredSourceWindows hα hτ hξ a D bits B C fixed F H small alphaCap hD G K hG hK
    growth fan] with n charge
  intro r R V z w p d k u o b entries cells bundles core powers rectangle reader l m g t header M Z X P L geo source windows
    hr hR RM Vcap rows ZZ hz cellsN groups team groupCount dEq axes cw rw word hw hb emitted geom
  obtain ⟨wordCost,out⟩ := geometrySubarrays_le (k:=k) (u:=u) hw hb emitted
  have bound := nat_le_ceiling geom
  exact charge r R V z w (2^p+2^d) k u o b entries cells bundles core powers rectangle reader l m g t header
    hr hR RM Vcap rows ZZ hz cellsN groups team groupCount dEq axes cw rw word (wordCost.trans bound) (out.trans bound) geom

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockFinish
section
/-! # The post-call window on an actual returning signed trace

The tally of one team can return on a noncanonical global guess. The
trace bound uses only this team's checked row, obtained by inverting its
own run. This gives the same uniform finish window prior to proving global
agreement of the common fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyCellReports
open BorderVNP.Cube BorderVNP.Cube.Tally

variable {w n b h K s : ℕ}

/-- Physical inputs to the selected-ID writer at the actual private-call return. -/
structure IDInputs (pub : Arg → Word w) (m : Memory w) (id : TableEntry n b h K s → ℕ)
    (f : DiagonalTallyPacketEmit.Frame) (v : Fin f.count → DiagonalTallyPacketEmit.Visit n b h K s)
    (table dst : ℕ) : Prop where
  resident : f.resident (readings pub) (readings m)
  fit : f.Fits (readings m) w (pub 0).val
  recipe : f.recipeAt (readings m) n b h K s
  triples : ∀ i, (v i).tripleAt (readings m) (f.triples+3*i.val)
  banks : ∀ i, VertexAt m (v i).base (v i).selector (v i).vertex (v i).ends (v i).supply
  zero : (m f.zeroAddr).val=0
  one : (m f.oneAddr).val=1
  below : ∀ i, ∀ r ∈ Cube.Tally.recipe (v i).selector (v i).vertex b s,
    r.address (v i).base f.zeroAddr f.oneAddr < f.descriptors
  tableWord : (m ((pub 0).val+47)).val=table
  dstWord : (m ((pub 0).val+71)).val=dst
  deck : ∀ k < 2^argumentWidth n b h K s,
    (m (table+k)).val=idTable (selectorOrder n K h) (vertexOrder _) id k
  tableRoom : table+2^argumentWidth n b h K s ≤ f.descriptors
  apart : f.refs+f.count*f.width ≤ dst
  dstRoom : dst+f.count < 2^w

private theorem aligned_cost (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    {s m es t mt} (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (ready : AlignedAllocationInput a pub m os xs p) (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt) :
    traceCost es ≤ alignTallies.slots+allocateTallies.slots+a.work w os := by
  have matchRow := alignedAllocateAndEvaluate_sound a pub mac s m os xs p ready run
  obtain ⟨e₀,r₀,m₀,align,c₀,image,_⟩ := alignTallies_runs pub mac s m _ _ ready.seed.2.1 ready.seed.2.2.1
    (by have := ready.frameFit; omega) (Nat.le_add_left _ _)
  change readings m₀ = Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  have input := ready.after_align image
  obtain ⟨e₁,r₁,m₁,alloc,c₁,mem,dir,frame,ptr⟩ := allocateTallies_runs a pub mac r₀ m₀ p input.seed input.fit input.frameFit
  have source := a.source_after_allocation pub m₀ m₁ os xs p input.fit mem dir frame ptr input.operands input.operandsDisjoint
    input.broadcastDisjoint input.count input.coords input.sums input.raw input.number input.lengths
  obtain ⟨e₂,r₂,m₂,ev,c₂,_,_⟩ := evaluateTallies_runs a pub mac r₁ m₁ os xs p source matchRow
  have assembled : Runs pub mac alignedAllocateAndEvaluate s m (e₀++(e₁++e₂)) r₂ m₂ := align.seq (alloc.seq ev)
  obtain ⟨eq,_,_⟩ := run.unique_of_deterministic (by decide) assembled
  rw [eq]
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at c₀ c₁ c₂ ⊢
  omega

/-- The ID lookup, cube suffix and aligned tallies incur the explicit
post-call allowance. The source following the suffix is the real native
memory image. No cost or successful global row equality is assumed. -/
theorem finish_traceCost (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (id : TableEntry n b h K s → ℕ) (f : DiagonalTallyPacketEmit.Frame)
    (visits : Fin f.count → DiagonalTallyPacketEmit.Visit n b h K s) (table dst demand : ℕ)
    (a : Arena) {l : ReportLayout} (cells : List (ReportCell l)) (q : ReportCursor)
    (sf : DiagonalTallyCubeSuffix.Frame) (same : sf.count=f.count)
    (trueAddr : ℕ) (ids : Fin sf.count → ℕ) (xs : List (List Bool)) (ptr pubWords powers : ℕ)
    (countFields : cells.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords) (use : teamWeighted cells ≤ powers)
    (s₀ : Bank w) (m : Memory w) (load : IDInputs pub m id f visits table dst)
    (suffix : ∀ mu : Memory w, (∀ i : Fin f.count,(mu (dst+i.val)).val=id ((visits i).entry demand)) →
      (∀ j,j<f.descriptors ∨ dst+f.count≤j → mu j=m j) → sf.resident (pub 0).val (readings mu))
    (dirRoom : (pub 0).val+95<2^w) (rowRoom : sf.start+5*sf.count<2^w) (idRoom : sf.ids+sf.count<2^w)
    (ready : ∀ mu mv : Memory w, (∀ i : Fin f.count,(mu (dst+i.val)).val=id ((visits i).entry demand)) →
      (∀ j,j<f.descriptors ∨ dst+f.count≤j → mu j=m j) →
      readings mv=sf.image (pub 0).val (readings mu) →
      AlignedAllocationInput a pub mv (cellOperands cells q++sf.packetOperands (pub 0).val trueAddr ids) xs ptr)
    {es t mt} (run : Runs pub mac (finishExpansion signedOccurrences) s₀ m es t mt) :
    traceCost es ≤ packetIDTicks f.count f.width+
      (64*(pubWords+powers+f.count)+512*(a.teams+1)*(a.dim+1)*(w+1)) := by
  obtain ⟨_,_,es₀,es₁,rfl,rOcc,rComp⟩ := Runs.seq_iff.mp run
  obtain ⟨u,mu,ei,er,rfl,rID,rNext⟩ := Runs.seq_iff.mp rOcc
  obtain ⟨v,mv,esf,ea,rfl,rSuffix,rAlign⟩ := Runs.seq_iff.mp rNext
  obtain ⟨ys,uy,my,found,bid,values,keep,_⟩ := DiagonalTallyPacketEmit.producePacketIDs_runs_separated pub mac s₀ m
    f visits id table dst demand load.resident load.fit load.recipe load.triples load.banks load.zero load.one
    load.below load.tableWord load.dstWord load.deck load.tableRoom load.apart load.dstRoom
  obtain ⟨he,hu,hm⟩ := found.unique_of_deterministic (by decide) rID
  subst ys
  subst uy
  subst my
  obtain ⟨zs,vz,mz,store,bsuf,image,_⟩ := DiagonalTallyCubeSuffix.appendCubeOperands_runs sf pub mac u mu
    (suffix mu values keep) dirRoom rowRoom idRoom
  obtain ⟨hz,hv,hmem⟩ := store.unique_of_deterministic (by decide) rSuffix
  subst zs
  subst vz
  subst mz
  have source := ready mu mv values keep image
  have joined := alignedAllocateAndEvaluate_iff_finish.mpr (rAlign.seq rComp)
  have ba := aligned_cost a pub mac _ _ ptr source joined
  have sparse := alignedWork_le a cells q sf.count
    (fun i => packetOperand sf.parameters (sf.ids+i.val) sf.zeroAddr ((pub 0).val+82) trueAddr (ids i))
    (fun _ => rfl) pubWords powers w countFields use source.count.symm source.fit.width
  change _ ≤ 64*(pubWords+powers+sf.count)+512*(a.teams+1)*(a.dim+1)*(w+1) at sparse
  have c := ba.trans sparse
  rw [same] at c bsuf
  unfold packetIDTicks
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at bid bsuf c ⊢
  omega

/-- The explicit native finish charge is at most its length-only phase
allowance when the reported vertex count comes from the owned row traversal. -/
theorem finish_window {n b h K s width pubWords powers vertices units teams dim w : ℕ}
    (positive : 1 ≤ units)
    (visited : vertices ≤ TeamRowClock.physicalCoefficient n b h K s*units) :
    packetIDTicks vertices width+(64*(pubWords+powers+vertices)+512*(teams+1)*(dim+1)*(w+1)) ≤
      cubeCoefficient n b h K s width*units+
        64*(pubWords+powers+TeamRowClock.physicalCoefficient n b h K s*units)+512*(teams+1)*(dim+1)*(w+1) := by
  have q := packetID_window n b h K s width vertices units positive visited
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockRawGroup
section
/-! # The native owned-group clock on one processor's actual receiving intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube BorderVNP.Cube.Tally Physical Physical.Owned Scatter Padding.Banks
open TeamRows TeamRowSources TeamRowClock RoutingISA.CubeArena RoutingISA.OwnedStages VPVNP.BurstRAM
open private diagonalRoleReturn from OAI.Fused.W0021

variable {a : CubeArena.Layout} {w frame team : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}

set_option maxHeartbeats 1600000

/-- Measure the callback selected by the genuine quotient and remainder,
including its stores and the three cursor values required by the row induction. -/
theorem rawVisit_measured (P : a.RawInputs frame team decl copies owner pub original)
    (views : LocalReceived a frame team decl owner original) (q : Fin (a.header.d*a.header.d)) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let src := source l a.powerBase a.n
    wordOwner owner (q.val/l.d) = team → (∀ x ∈ src, m x = original x) →
    readings r 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q.val →
    TeamRowPrepare.ReadyRow l (readings m) q.val (.ofWords r m) →
    Runs pub mac (if q.val/l.d = q.val%l.d then diagonalRole a.n a.b a.h a.K a.s else strictRole a.n a.b a.h a.K a.s) r m es t mt →
    traceCost es ≤ physicalCostAt l a.header.blocks a.b a.h a.K a.s decl.1 q.val ∧
      (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+(if q.val/l.d = q.val%l.d then 0 else 3*strictVertices a.n l.d a.header.blocks) ∧
      readings t 22 = q.val ∧ readings t 23 = l.d*l.d := by
  intro l src owned same cursor prep run
  let v := pairAt a.header.d q
  have keyAt : key v = q.val := congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
  have digits := key_digits v
  rw [keyAt] at digits
  change wordOwner owner (q.val/a.header.d) = team at owned
  have owns : owner v.1 = team := by simpa only [digits.1,wordOwner,dite_eq_left v.1.isLt] using owned
  have equal : q.val/l.d = q.val%l.d ↔ v.1 = v.2 := by
    change q.val/a.header.d = q.val%a.header.d ↔ _
    rw [digits.1,digits.2]
    exact ⟨Fin.ext,congrArg Fin.val⟩
  rw [physicalCostAt_pair l a.header.blocks a.b a.h a.K a.s decl.1 q]
  change traceCost es ≤ physicalRoleTicks a.header.blocks a.b a.h a.K a.s decl.1 v.1 v.2 ∧ _
  have strict (p : Symbols a.header.d) (high : Bool) (order : oriented p high = v) (different : v.1 ≠ v.2) :
      traceCost es ≤ physicalRoleTicks a.header.blocks a.b a.h a.K a.s decl.1 v.1 v.2 ∧
        (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+3*strictVertices a.n l.d a.header.blocks ∧
        readings t 22 = q.val ∧ readings t 23 = l.d*l.d := by
    have ho := order.symm ▸ owns
    have k : key (oriented p high) = q.val := (congrArg key order).trans keyAt
    have path := (ite_eq_right (different ∘ equal.mp)) ▸ run
    obtain ⟨cost,keep,endAt,next,limit⟩ := rawStrictRole_measured P views p high ho same (k.symm ▸ cursor) (k.symm ▸ prep) path
    rw [order] at cost
    exact ⟨cost,keep,endAt,next.trans k,limit⟩
  rcases lt_trichotomy v.1 v.2 with lo | eq | hi
  · rw [ite_eq_right (lo.ne ∘ equal.mp)]
    exact strict ⟨v,lo⟩ false rfl lo.ne
  · simp only [ite_eq_left (equal.mpr eq),Nat.add_zero]
    have k : key (v.1,v.1) = q.val := by rw [eq,show (v.2,v.2) = v from Prod.ext eq.symm rfl]; exact keyAt
    have path := (ite_eq_left (equal.mpr eq)) ▸ run
    have cost := rawDiagonalRole_cost P v.1 same (k.symm ▸ prep) path
    obtain ⟨keep,endAt,next,limit⟩ := diagonalRoleReturn P v.1 same (k.symm ▸ prep) path
    exact ⟨by rwa [← eq],keep,endAt,next.trans k,limit⟩
  · rw [ite_eq_right (hi.ne' ∘ equal.mp)]
    exact strict ⟨v.swap,hi⟩ true rfl hi.ne'

/-- Every returning native traversal at this team fits its schedule's allowance,
even when other teams' packet selectors, row claims, or histories are invalid. -/
theorem rawOwnedGroups_traceCost (P : a.RawInputs frame team decl copies owner pub original)
    (views : LocalReceived a frame team decl owner original)
    (run : Runs pub mac (ownedGroups a.n a.b a.h a.K a.s) r original es t mt) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    traceCost es ≤ 4+(TeamRows.ticks l (wordOwner owner) (physicalCostAt l a.header.blocks a.b a.h a.K a.s decl.1)+11) := by
  intro l
  let old (m : Memory w) := ∀ x ∈ source l a.powerBase a.n, m x = original x
  let I (q : ℕ) (v : Word w) (m : Memory w) :=
    old m ∧ v.val = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q
  have inv (m : Memory w) (same : old m) :=
    source_inventory (l := l) P.fields P.directory P.owners same
  have visit (q : ℕ) (hq : q < l.d*l.d)
      (owned : wordOwner owner (q/l.d) = l.teamID) (u : Bank w) (mu : Memory w) (same : old mu)
      (cursor : readings u 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q)
      (prep : TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu)) (ys v mv)
      (path : Runs pub mac (if q/l.d=q%l.d then diagonalRole a.n a.b a.h a.K a.s else strictRole a.n a.b a.h a.K a.s) u mu ys v mv) :=
    rawVisit_measured P views ⟨q,hq⟩ owned same cursor prep path
  obtain ⟨H,zero,_⟩ := ownedGroups_return_induction a.n a.header.blocks a.b a.h a.K a.s l (wordOwner owner)
    (fun _ => old) a.vertexBase P.fits P.seed.frame (fun _ _ => rfl) (fun _ => inv) (fun _ _ _ _ same => same)
    (fun q hq owned u mu same cursor prep ys v mv path => by
      obtain ⟨_,keep,ret⟩ := visit q hq owned u mu same cursor prep ys v mv path
      exact ⟨fun x hx => (keep x hx).trans (same x hx),ret⟩) run
  apply ownedHistory_traceCost (wordOwner owner) (physicalCostAt l a.header.blocks a.b a.h a.K a.s decl.1) H I
  · exact ⟨fun _ _ => rfl,by simpa only [vertexPrefix,Finset.range_zero,Finset.sum_empty,Nat.mul_zero,Nat.add_zero,readings] using zero⟩
  · intro j _ k mem h miss
    exact ⟨h.1,by simpa only [vertexPrefix,Finset.sum_range_succ,miss,false_and,ite_false,Nat.add_zero] using h.2⟩
  · intro j hj k mem h
    exact (inv mem h.1).2.2 _ (pairAt l.d ⟨j,hj⟩).1.isLt
  · intro j hj u mu ys v mv h owned prep path
    obtain ⟨cost,keep,out,_⟩ := visit j hj owned u mu h.1 h.2 prep ys v mv path
    refine ⟨cost,fun x hx => (keep x hx).trans (h.1 x hx),?_⟩
    change readings v 7 = _
    have cur : readings u 7 = _ := h.2
    change readings v 7 = readings u 7+(if j/l.d=j%l.d then 0 else 3*strictVertices a.n l.d a.header.blocks) at out
    rw [out,cur]
    by_cases eqn : j/l.d=j%l.d <;> simp [vertexPrefix,Finset.sum_range_succ,owned,eqn,Nat.mul_add,Nat.add_assoc]

/-- Raw words on the incident sides and an installed finite arena suffice for
the measured physical row clock. The lengths are needed only at owned sides. -/
theorem rawOwnedGroups_of_words (a : CubeArena.Layout) (frame team : ℕ) (decl : LengthDeclaration a.n a.header.d)
    (copies : 1 ≤ a.K) (owner : Fin a.header.d → ℕ) (room : a.ReplayRoom w frame)
    (words : a.ScannerWords frame team decl.1.val owner (readings pub) (readings original) decl.2)
    (views : LocalReceived a frame team decl owner original)
    (run : Runs pub mac (ownedGroups a.n a.b a.h a.K a.s) r original es t mt) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    traceCost es ≤ 4+(TeamRows.ticks l (wordOwner owner) (physicalCostAt l a.header.blocks a.b a.h a.K a.s decl.1)+11) :=
  rawOwnedGroups_traceCost (a.rawInputs_of_words frame team decl copies owner pub original
    room.axes room.alphabet room.payload room.positive room.primary room.stopFit room.fixedFit room.capFit words) views run

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockControls
section
/-! # The owned and control prefix at one returning processor

The scheduling guard bounds the incidence and declared tails actually seen
by this team. Its native owned rows are charged using the received bits, and
the subsequent padding, cable scatter, bundle and control passes begin at
the same returned memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube Physical TeamRowClock TeamRowSources Finset VPVNP.BurstRAM
open BorderVNP.FiniteEvaluator.OpenSuffix
open private returning_test_cost from OAI.Fused.B0392x3

/-- The owned loop consults the owner word only at a valid symbol ordinal. -/
theorem ownerTicks_congr (l : TeamRowPrepare.Layout) (owner other cost : ℕ → ℕ)
    (agree : ∀ u : Fin l.d, owner u.val=other u.val) : TeamRows.ticks l owner cost=TeamRows.ticks l other cost := by
  unfold TeamRows.ticks
  congr 2
  apply sum_congr rfl
  intro j hj
  let q : Fin (l.d*l.d) := ⟨j,mem_range.mp hj⟩
  have eq := agree q.divNat
  change owner (j/l.d)=other (j/l.d) at eq
  rw [eq]

variable {w r X width : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {a : CubeArena.Layout} {orig assigned : ℕ → ℕ} {D : LengthDeclaration a.n a.header.d} {team : Fin (r+1)}
    {A : Type*} [Fintype A] {label : Fin a.cells → Label (a.n+1) a.header.d} {recv : A → Fin a.cells} {incoming : A → ℕ}
    {initial middle final : Memory w} {s u t : Bank w} {es fs : List (TeamRAM.Event w)}

set_option quotPrecheck false

local notation "head" => (pub 0).val
local notation "weights" => LocalRow.weightLayout a head D.1.val
local notation "teams" => LocalRow.teamLayout a r
local notation "owner" => (fun z : Fin a.header.d => assigned (a.ownerBase+z.val))
local notation "host" => HostScatter.Layout.fromFrame head (readings middle)
local notation "pad" => Padding.Layout.fromFrame head (readings middle)

/-- The two real returning fragments fit the local cube window, plus the
public six-word bundle and owned-control arrays. The source premises concern
only this processor's incoming intervals and the public schedule. -/
theorem ownedControls_charge (copies : 1 ≤ a.K) (room : a.ReplayRoom w head)
    (words : a.ScannerWords head team.val D.1.val owner (readings pub) (readings initial) D.2)
    (views : LocalReceived a head team.val D owner initial)
    (schedule : GroupWeights.ScheduleResult weights teams orig assigned)
    (image : GroupWeights.PhysicalImage weights orig a.header.blocks a.b a.K a.h D label recv incoming)
    (positive : 0 < a.h*a.b) (alphabet : 0 < a.header.d)
    (pass : (TeamBudget.Layout.mk (r+1) X a.teamTotals).Passes assigned) (used : ℕ → ℕ)
    (tail : Padding.TailHeader D.1 owner (Function.Embedding.refl ℕ) team.val pad (readings middle) used
      a.header.blocks a.b a.h a.K a.s)
    (site : (host).team=team.val) (cables : (host).ScheduledCables (readings middle) (a.header.blocks*(a.h*a.b)) D.1 owner)
    (H : Inputs) (ready : Ready H head (readings middle) w)
    (groups : Runs pub mac (TeamRows.ownedGroups a.n a.b a.h a.K a.s) s initial es u middle)
    (control : Runs pub mac code u middle fs t final) :
    traceCost es+traceCost fs ≤
      82*(host).count+cubeCoefficient a.n a.b a.h a.K a.s width*(a.alphabet^2+X+1)+
        (Packing.BundleDirectory.setup.slots+16*H.bundles.cells+30*H.bundles.bundles+1)+
        (CellControlRows.setup.slots+H.control.cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots) ∧
      readings final=H.image head (readings middle) := by
  let l := a.scanner head team.val D.1.val a.rowSelectorBits
  let role := TeamRows.physicalCostAt l a.header.blocks a.b a.h a.K a.s D.1
  have owned := rawOwnedGroups_of_words a head team.val D copies owner room words views groups
  change traceCost es ≤ 4+(TeamRows.ticks l (TeamRows.wordOwner owner) role+11) at owned
  have same := ownerTicks_congr l (TeamRows.wordOwner owner) (fun j => assigned (a.ownerBase+j)) role
    (fun j => by have hj : j.val < a.header.d := j.isLt; simp only [TeamRows.wordOwner,dite_eq_left hj])
  rw [same] at owned
  have native := BorderVNP.FiniteEvaluator.OpenSuffix.run H (pub:=pub) (mac:=mac) (s:=u) ready
  have cap := returning_test_cost native (by decide) control
  have body := cubeTicks_le schedule image team l rfl rfl X a.s width positive alphabet pass pad (readings middle) used tail
    host (readings middle) site cables
  dsimp only at body
  rw [HostScatter.program_ticks] at body
  change 4+(TeamRows.ticks l (fun j => assigned (a.ownerBase+j)) role+11)+(pad).budget (readings middle)+
    (68+82*(host).count+22*(host).incident (readings middle))+_+_ ≤
    82*(host).count+cubeCoefficient a.n a.b a.h a.K a.s width*(a.alphabet^2+X+1) at body
  dsimp only [Inputs.cost] at cap
  exact ⟨by omega,(native.sound control).2⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepReportAllocation
section
/-! # Native report returns from the original physical allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation
open private tape_map from_cells from_bundles from OAI.Fused.B0374x0

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- Construct the finite tape bijection's physical input from the original grouped
headers, incoming private site strings, allocation and published frame words. -/
theorem ReportAllocation.preparedInput (alloc : ReportAllocation pre post banks l cs q)
    (fp : (pub 0).val=l.frame) (seeded : l.seed q cs.length (readings m))
    (data : ReportDirectory.InputData cs w description pre.bound.bundles (readings m))
    (site : SiteIntervals cs description banks.stride) (ctl : l.control+28 ≤ banks.bankStart)
    (privateEnd : ∀ c∈cs, c.privateWires+c.supplied+c.tailWidth<2^w)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w)
    (raw : l.fieldWidth+l.bodyCap < 2^w) (space : post.fresh < 2^w) :
    PreparedReportInput pub m cs q description := by
  have frame := alloc.frameBefore
  have banksBelow := alloc.bankBefore
  have before := alloc.preBefore
  have own := alloc.owned_le
  have low : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
  have high : post.start ≤ post.fresh := by
    simp only [AfterTasks.fresh,AfterTasks.descriptors,AfterTasks.refs,AfterTasks.packed,
      AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have head : l.headers+6*cs.length ≤ pre.limit := by
    rw [alloc.headers,BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges]
    omega
  exact ⟨fp,alloc.initial ▸ rfl,seeded,by omega,by omega,by omega,raw,
    fun a => alloc.cellInputs_tape w description (readings m) data site ctl privateEnd width coords space a 0⟩

private theorem cell_bitWrite {l : ReportLayout} (cs : List (ReportCell l)) (c : ReportCell l)
    (hc : c∈cs) (q : ReportCursor) :
    ⟨c.external+c.supplied,c.bits.map Bool.toNat⟩ ∈ cellWrites cs q := by
  induction cs generalizing q with
  | nil => simp at hc
  | cons d ds ih =>
    rcases List.mem_cons.mp hc with rfl | tail
    · simp [cellWrites,ReportCell.writes,ReportCell.finalWrites]
    · exact List.mem_append_right _ (ih tail (d.after q))

variable (alloc : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w)

include alloc

/-- For every decoded owned cell, the returned memory supplies its actual count digits
and per-copy use flags to the private checker at the assigned physical addresses. -/
theorem reportReturnEquiv_cellBits (tape : ReportTape cs) :
    let mt := (reportReturnEquiv seed mac s tape).val.2.2
    ∀ c ∈ cellsOfTape cs tape,
      (∀ g j, (mt (c.external+c.supplied+g.val*l.countWidth+j.val)).val=(c.counts g j).toNat) ∧
      useBitsAt (readings mt) (c.external+c.supplied+l.gadgets*l.countWidth) c.bundles := by
  have image := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [prepareWrites_image] at image
  have assigned : ReportAllocation pre post banks l (cellsOfTape cs tape) q := alloc.tape _ _
  dsimp only
  intro c hc
  apply c.readBits (readings (reportReturnEquiv seed mac s tape).val.2.2)
  unfold literalBitsAt
  rw [image]
  exact writes_readback _ _ assigned.prepareWrites_pairwise _
    (List.mem_append_left _ (cell_bitWrite _ c hc q))

/-- The same returned memory supplies the consecutive five-word descriptor array,
its indirect count and use operands, and the addressed literals consumed by tallying. -/
theorem reportReturnEquiv_supplied (tape : ReportTape cs)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (zero : (m l.zeroAddr).val=0) (wpos : 0<w) (dim : l.parameters+l.gadgets ≤ 2^w) (width : l.countWidth ≤ w)
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w) :
    let mt := (reportReturnEquiv seed mac s tape).val.2.2
    let rows := cellsOfTape cs tape
    DiagonalTallyMaterialize.supplied mt (cellEnd rows q) q.descriptors (cellOperands rows q) := by
  have assigned : ReportAllocation pre post banks l (cellsOfTape cs tape) q := alloc.tape _ _
  apply assigned.supplied _ _ (reportReturnEquiv_spec seed mac s tape).2.2 zeroLo zeroHi zero wpos dim width
  intro c hc b hb p hp
  obtain ⟨d,hd,j,rfl⟩ := from_cells _ cs 0 hc
  obtain ⟨t,ht,k,rfl⟩ := from_bundles _ d.bundles _ hb
  exact source d hd t ht p hp

omit alloc in
private theorem tapeOriginal (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ) :
    originalFields (tapeBundles a p bs)=originalFields bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [tapeBundles,originalFields,List.map_cons,List.sum_cons]
    exact congrArg (fun n => 1+b.positions.length+n) (ih _)

omit alloc in
/-- A single clock, computed from the original owner metadata before any guesses,
bounds every report return. It charges the actual expanded marked occurrences. -/
theorem reportReturnEquiv_clock (tape : ReportTape cs) :
    traceCost (reportReturnEquiv seed mac s tape).val.1 ≤
      54+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*cs.length+
        129*teamOriginal cs*(l.fieldWidth+1)+131*teamWeighted cs := by
  have clock := (reportReturnEquiv_weight_cost seed mac s tape).2
  let a := fun i => if h : i < (reportBits cs).length then tape ⟨i,h⟩ else false
  change traceCost _ ≤ 54+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*(tapeCells a 0 cs).length+
    129*teamOriginal (tapeCells a 0 cs)*(l.fieldWidth+1)+131*teamWeighted (tapeCells a 0 cs) at clock
  simpa only [tapeCells_length,teamOriginal,teamWeighted,
    tape_map a (fun c => originalFields c.bundles) (fun c j => tapeOriginal _ _ _) cs 0,
    tape_map a (fun c => weightedCopies c.bundles)
      (fun c j => by simp [ReportCell.withTape,weightedCopies]) cs 0] using clock

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
section
/-! # Seeding the native report tape from the two physical owner directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open RoutingISA DiagonalTallyAllocation VPVNP.BurstRAM
open private published_read data_banks from OAI.Fused.B0374x0

variable {w description : ℕ} {pub : Arg → Word w} {m : Memory w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {l : ReportLayout} {q : ReportCursor}
    (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (raw : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)

private theorem publishedSeed (bind : Bindings pre d rows l) (seed : l.seed q (raw (l.frame+90)) raw)
    (controlBefore : l.control+28 ≤ banks.bankStart) (controlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (frameBefore : l.frame+96 ≤ banks.bankStart) (bankBefore : banks.bankStart ≤ pre.start) :
    let middle := grouped d owner source raw
    let cs := directoryCells d rows l owner source middle counts
    l.seed q cs.length (rows.published middle) := by
  intro middle cs
  have cuts := data_banks d rows l bind
  have keep (a : ℕ) (ha : a<pre.start) (ne : a≠l.frame+90) : rows.published middle a=raw a := by
    rw [published_read _ _ _ (by simp only [CellControlRows.Layout.outputs,bind.frame]; omega)]
    exact d.image_outside _ raw d.cells a (.inl (by omega)) (.inl (by omega))
  have fr (j : ℕ) (hj : j<96) (hn : j≠90) := keep (l.frame+j) (by omega) (by omega)
  have ct (j : ℕ) (hj : j<28) := keep (l.control+j) (by omega) (by omega)
  obtain ⟨p92,_,p95,p81,p44,c17,c19,c22,c23,c24,c25,c26,c27⟩ := seed
  refine ⟨(fr 92 (by decide) (by decide)).trans p92,?_,(fr 95 (by decide) (by decide)).trans p95,
    (fr 81 (by decide) (by decide)).trans p81,(fr 44 (by decide) (by decide)).trans p44,
    (ct 17 (by decide)).trans c17,(ct 19 (by decide)).trans c19,(ct 22 (by decide)).trans c22,
    (ct 23 (by decide)).trans c23,(ct 24 (by decide)).trans c24,(ct 25 (by decide)).trans c25,
    (ct 26 (by decide)).trans c26,(ct 27 (by decide)).trans c27⟩
  simp [CellControlRows.Layout.published,bind.frame,cs,directoryCells]

/-- The original frame pointers and private site receipts give the native tape
bijection at the end of stable bundle grouping and compact owned-row publication.
Slot 90 is obtained from the actual number of owned cells at this return. -/
theorem preparedInput_owned (bind : Bindings pre d rows l) (fp : (pub 0).val=l.frame)
    (seed : l.seed q (raw (l.frame+90)) raw) (rowRoom : rows.Room w) (ctl : l.ScannerControls raw)
    (controlBefore : l.control+28 ≤ banks.bankStart) (controlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (∃ c∈directoryCells d rows l owner source (grouped d owner source raw) counts, (owner j).val=c.number) →
      (source j).delivered l description raw ∧ (source j).SiteRoom l w description)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets<2^w)
    (rawRoom : l.fieldWidth+l.bodyCap<2^w) (space : post.fresh<2^w) :
    let middle := grouped d owner source raw
    let cs := directoryCells d rows l owner source middle counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      (∀ c∈cs, c.privateWires+c.supplied+c.tailWidth<2^w) →
      readings m=rows.published middle → PreparedReportInput pub m cs q description := by
  intro middle cs alloc slots privateEnd image
  have data := physicalInput_owned d rows l owner source bind w description raw counts rowRoom ctl controlBefore
    controlFrame receipt alloc slots
  have ready := publishedSeed d rows owner source raw counts bind seed controlBefore controlFrame alloc.frameBefore
    (Nat.le_trans (Nat.le_add_right ..) alloc.bankBefore)
  exact alloc.preparedInput fp (image ▸ ready) (image ▸ data) slots controlBefore privateEnd width coords rawRoom space

/-- The seed also applies to a memory carrying the full site catalog. -/
theorem preparedInput (bind : Bindings pre d rows l) (fp : (pub 0).val=l.frame)
    (seed : l.seed q (raw (l.frame+90)) raw) (rowRoom : rows.Room w) (ctl : l.ScannerControls raw)
    (controlBefore : l.control+28 ≤ banks.bankStart) (controlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (source j).delivered l description raw ∧ (source j).SiteRoom l w description)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets<2^w)
    (rawRoom : l.fieldWidth+l.bodyCap<2^w) (space : post.fresh<2^w) :
    let middle := grouped d owner source raw
    let cs := directoryCells d rows l owner source middle counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      (∀ c∈cs, c.privateWires+c.supplied+c.tailWidth<2^w) →
      readings m=rows.published middle → PreparedReportInput pub m cs q description :=
  preparedInput_owned d rows owner source raw counts bind fp seed rowRoom ctl controlBefore controlFrame
    (fun j _ => receipt j) width coords rawRoom space

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentTaskReportWidths
section
/-! # Typed task-source extents in the actual returned report memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation
open private partitions bank_past_le from OAI.Fused.B0374x0
open private from_cells tape_map from OAI.Fused.B0374x0

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {w : ℕ}
    (alloc : ReportAllocation pre post banks l cs q)

private theorem tail_write (r : ReportCell l) (owned : r ∈ cs) (q : ReportCursor) :
    ⟨l.tailWidths+r.number,[r.tailWidth]⟩ ∈ cellWrites cs q := by
  induction cs generalizing q with
  | nil => simp at owned
  | cons d ds ih =>
    rcases List.mem_cons.mp owned with rfl | rest
    · simp [cellWrites,ReportCell.writes,ReportCell.finalWrites,r.external_end]
    · exact List.mem_append_right _ (ih rest _)

variable {old out : Memory w}
    (image : readings out=applyWrites (readings old) (prepareWrites cs q))

include alloc image in
/-- Read the genuine guessed width published for an owned cell. -/
theorem ReportAllocation.owned_tail_width (r : ReportCell l) (owned : r ∈ cs) :
    readings out (pre.tailWidths+r.number)=r.tailWidth := by
  rw [image,← alloc.widths]
  have rd := writes_readback (readings old) (prepareWrites cs q) alloc.prepareWrites_pairwise
    ⟨l.tailWidths+r.number,[r.tailWidth]⟩ (List.mem_append_left _ (tail_write r owned q))
  simpa only [Nat.add_zero,List.getElem_cons_zero] using rd ⟨0,by simp⟩

include alloc image in
/-- No guessed report from another cell changes an unowned cell's old width.
This includes the packed streams, supplemental rows, guessed bits and frame count. -/
theorem ReportAllocation.unowned_tail_width (c : Fin banks.cells)
    (unowned : ∀ r ∈ cs, r.number≠c.val) :
    readings out (pre.tailWidths+c.val)=readings old (pre.tailWidths+c.val) := by
  have parts := partitions alloc
  have lower := alloc.frameBefore
  have index := c.isLt.trans_le alloc.bankCells
  have address : pre.tailWidths+c.val < pre.supplement := Nat.add_lt_add_left index _
  have base : pre.start ≤ pre.tailWidths+c.val := Nat.le_add_right ..
  rw [image]
  apply writes_outside
  intro s hs
  rcases List.mem_append.mp hs with writes | finish
  · rcases cellWrites_range cs q s writes with stream | ⟨r,owned,inside⟩
    · simp only [cursorRange,ReportWrite.within,alloc.initial] at stream
      left; omega
    · have sep := unowned r owned
      have bankEnd := bank_past_le alloc owned
      have fits := (alloc.receiving r owned).2
      simp only [cellRange,ReportWrite.within,alloc.supplement,alloc.counters,alloc.widths] at inside
      omega
  · obtain rfl := List.mem_singleton.mp finish
    right; simp only [List.length_singleton]; omega

include alloc image in
/-- The report traversal never writes in the low public supplied-width directory. -/
theorem ReportAllocation.supply_count (a : ℕ) (frame : l.frame+35 < a) (bank : a < banks.bankStart) :
    readings out a=readings old a := by
  rw [image]
  apply writes_outside
  intro s hs
  rcases List.mem_append.mp hs with cell | finish
  · exact .inl (bank.trans_le (alloc.aboveBankStart s cell))
  · obtain rfl := List.mem_singleton.mp finish
    exact .inr frame

include alloc image in
/-- The returned task sources fit the physical receive stride at every global
cell. On owned cells the report writer supplies the new width. On unowned cells
the already initialized width and the public supplied count survive exactly. -/
theorem ReportAllocation.post_report_extents (supply : ℕ)
    (frame : l.frame+35 < supply) (below : supply+banks.cells ≤ banks.bankStart)
    (counts : ∀ r ∈ cs, readings old (supply+r.number)=r.supplied)
    (unowned : ∀ c : Fin banks.cells, (∀ r ∈ cs, r.number≠c.val) →
      readings old (supply+c.val)+readings old (pre.tailWidths+c.val) ≤ banks.stride) (c : Fin banks.cells) :
    readings out (supply+c.val)+readings out (pre.tailWidths+c.val) ≤ banks.stride := by
  have below' := Nat.add_lt_add_left c.isLt supply
  rw [alloc.supply_count image _ (by omega) (below'.trans_le below)]
  by_cases owner : ∃ r ∈ cs, r.number=c.val
  · obtain ⟨r,hr,num⟩ := owner
    rw [← num,alloc.owned_tail_width image r hr,counts r hr]
    exact (alloc.receiving r hr).2
  · have absent (r : ReportCell l) (hr : r ∈ cs) : r.number≠c.val := fun eq => owner ⟨r,hr,eq⟩
    rw [alloc.unowned_tail_width image c absent]
    exact unowned c absent

variable {arena : SignedTaskArena.Layout} {pub : Arg → Word w} {description : ℕ}

/-- For every genuinely returned tape, the task builder's source extents fit
the signed arena. Only the pre-report high bank needs to start at zero on cells
this team does not own. The original geometry supplies every public count. -/
theorem reportReturnEquiv_task_extents (assigned : ReportAllocation arena.before arena.after banks l cs q)
    (seed : PreparedReportInput pub old cs q description) (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (tape : ReportTape cs) (offsets : ℕ)
    (cells : banks.cells=arena.cube.cells) (stride : banks.stride=arena.cube.cellStride)
    (frame : l.frame+35 < offsets+2*arena.cube.cables)
    (below : offsets+2*arena.cube.cables+arena.cube.cells ≤ banks.bankStart)
    (counts : ∀ r ∈ cs, readings old (offsets+2*arena.cube.cables+r.number)=r.supplied)
    (full : ∀ c : Fin banks.cells, readings old (offsets+2*arena.cube.cables+c.val)≤banks.stride)
    (blank : ∀ c : Fin banks.cells, readings old (arena.before.tailWidths+c.val)=0)
    (c : ℕ) (hc : c < arena.cube.cells) :
    let mem := readings (reportReturnEquiv seed mac reg tape).val.2.2
    mem (offsets+2*arena.cube.cables+c)+mem (arena.before.tailWidths+c) ≤ arena.cube.cellStride := by
  intro mem
  have image := (reportReturnEquiv_spec seed mac reg tape).2.2
  rw [prepareWrites_image] at image
  let actual : ReportAllocation arena.before arena.after banks l (cellsOfTape cs tape) q := assigned.tape _ _
  rw [← stride]
  apply actual.post_report_extents image _ frame (cells ▸ below) _ _ ⟨c,cells ▸ hc⟩
  · intro r hr
    obtain ⟨d,hd,j,rfl⟩ := from_cells _ cs 0 hr
    exact counts d hd
  · intro c _
    simpa only [blank,Nat.add_zero] using full c

/-- At the native report return, bound a cell precisely when the retained
physical owner word assigns that cell to this team. Every such cell has its
own report, whose supplied and tail widths fit the receiving bank. -/
theorem reportReturnEquiv_owned_extents (assigned : ReportAllocation arena.before arena.after banks l cs q)
    (seed : PreparedReportInput pub old cs q description) (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (tape : ReportTape cs) (offsets team : ℕ)
    (stride : banks.stride=arena.cube.cellStride)
    (frame : l.frame+35 < offsets+2*arena.cube.cables)
    (below : offsets+2*arena.cube.cables+arena.cube.cells ≤ banks.bankStart)
    (hostLow : l.frame+35 < arena.cube.hostDirectory)
    (hostEnd : arena.cube.hostDirectory+2*arena.cube.cells ≤ banks.bankStart)
    (counts : ∀ r ∈ cs, readings old (offsets+2*arena.cube.cables+r.number)=r.supplied)
    (roster : ∀ c<arena.cube.cells, readings old (arena.cube.hostDirectory+2*c)=team →
      ∃ r∈cs,r.number=c) (c : ℕ) (hc : c<arena.cube.cells) :
    let mem := readings (reportReturnEquiv seed mac reg tape).val.2.2
    mem (arena.cube.hostDirectory+2*c)=team →
      mem (offsets+2*arena.cube.cables+c)+mem (arena.before.tailWidths+c) ≤ arena.cube.cellStride := by
  intro mem owns
  have image := (reportReturnEquiv_spec seed mac reg tape).2.2
  rw [prepareWrites_image] at image
  let actual : ReportAllocation arena.before arena.after banks l (cellsOfTape cs tape) q := assigned.tape _ _
  have oldOwner := (actual.supply_count image (arena.cube.hostDirectory+2*c) (by omega) (by omega)).symm.trans owns
  obtain ⟨s,hs,number⟩ := roster c hc oldOwner
  have same : (cellsOfTape cs tape).map ReportCell.number=cs.map ReportCell.number :=
    tape_map _ _ (fun _ _ => rfl) cs 0
  have numbered : c ∈ (cellsOfTape cs tape).map ReportCell.number := same ▸ List.mem_map.mpr ⟨s,hs,number⟩
  obtain ⟨r,hr,atCell⟩ := List.mem_map.mp numbered
  have supply : readings old (offsets+2*arena.cube.cables+r.number)=r.supplied := by
    obtain ⟨d,hd,j,rfl⟩ := from_cells _ cs 0 hr
    exact counts d hd
  dsimp only [mem]
  rw [←atCell,actual.supply_count image _ (by omega) (by omega),actual.owned_tail_width image r hr,supply,←stride]
  exact (actual.receiving r hr).2

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowLabelPublished
section
/-! # Label scratch on the compact directory produced by the native geometry

Both incoming sparse tables have their physical widths and valid endpoint
names after the private placement and compact publication. The transmitted
pin vector supplies the chooser's output arrays on that same memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open VPVNP.BurstRAM BorderVNP.Cube CubeHeaderInstall

/-- The actual memory returned by the delivery writer meets all requirements
of the two public label passes, using the physical intercell volume and the
maximum literal demand of all teams for the arithmetic envelope. -/
theorem labelPrefixFits_published {W D s n d k b : ℕ} {pub : Arg → Word W} {f : BroadcastFrame}
    {raw : List Bool} (a : CubeArena.Layout) (old : Fin 81 → Word W)
    (fresh profile gates outputs width off ell : ℕ) (start mid : Memory W)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw start)
    {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s a.cables n a.cells d k b σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (small : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (hb : b ≤ W) (positive : 0 < a.cells)
    (dir : Directory.Layout) (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (block : ∀ key, bits (live key) = dir.block) (bounds : dir.DestinationBounds)
    (fields : 0 < dir.fields) (tails : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    (origin dest gap : ℕ)
    (img : RoutingOutputs.Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings start))
    (header : RoutingOutputs.Header (pub 0).val origin a.cables a.cells dir.entries (readings start))
    (demand : readings start ((pub 0).val+8) = dest)
    (prior : (pub 0).val+112 ≤ dest) (copy : f.dst+raw.length ≤ dest)
    (clear : (pub 0).val+9 < f.dst ∨ f.dst+raw.length ≤ (pub 0).val+9)
    (cables : origin+a.cables*3 ≤ a.publicBase) (frame : (pub 0).val+58 < a.header.header)
    (alpha : 0 < a.header.d) (top : a.stop < 2^W)
    (envelope : LabelIndex.wordEnvelope a.alphabet (Diagonal.ExternalSew.intercellWidth N cell +
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^W) :
    let base := (pub 0).val
    let q := RoutingOutputs.privateLayout base origin a.cables a.cells dir.entries dir.description gap
    let tables := RoutingOutputs.bases origin a.cables a.cells dir.entries
    let pp := Directory.ISA.placement (readings mid) q.raw
    let lp := Directory.ISA.placement (readings mid) tables.livePairs
    let rows := dir.directory pp lp
    let result := Directory.ISA.publish mid base dest rows
    q.Image (readings start) dir.entries (readings mid) → q.Fits W (readings start) →
    dest+7*rows.length ≤ origin → rows.length < 2^W →
    (∀ i : Fin rows.length, ∀ v ∈ rows[i.val].words, v < 2^W) →
    LabelPrefixFits base W (readings result) := by
  intro base q tables pp lp rows result placed room sep cnt rawFit
  let t := LabelIndex.layout base (readings result)
  obtain ⟨co,cc,loc,rc,cn⟩ := RoutingOutputs.chooser_header (readings start) mid rows header demand
    (show base+11 < origin by omega) (show base+11 < dest by omega) placed cnt
  change t.cables = origin at co
  change t.cableCount = a.cables at cc
  change t.deliveries = dest at loc
  change t.deliveryCount = rows.length at rc
  change t.cells = a.cells at cn
  let l : LabelIndex.Layout := { t with
    cables := origin
    cableCount := a.cables
    deliveries := dest
    deliveryCount := rows.length
    cells := a.cells }
  have same : l = t := by dsimp only [l]; rw [← co,← cc,← loc,← rc,← cn]
  obtain ⟨_,_,ep,_⟩ := RoutingOutputs.after_private_placement l N cell aux siteID edgeID portID F x
    net code small hk hb positive dir original live block bounds base gap (readings start) mid
    img placed room rfl (by change base+9 < origin; omega) (by change base+9 < dest; omega)
    (.inr sep) rawFit
  have volume := CableTriples.published_inputWidth l N cell aux siteID edgeID portID F x net code hk le_rfl hb mid
    (img.cable_after_private F hk hb _ _ base origin dir.description gap (readings start) mid placed)
    dir pp lp base bounds.processors fields bounds.block tails rfl (by change base+9 < dest; omega)
    (by change base+9 < origin; omega) (.inr sep) rawFit
  change LabelIndex.Endpoints l (readings result) at ep
  change LabelIndex.inputWidth l (readings result) ≤ _ at volume
  rw [same] at ep volume
  have finalPins := pins.placedDirectory origin a.cables a.cells dir.entries dir.description gap dest rows
    placed (by omega) (by omega) prior copy clear
  apply finalPins.labelPrefixFits a old fresh profile gates outputs width off ell ep cc cn
    (show t.cables+t.cableCount*3 ≤ a.publicBase by omega)
    (show t.deliveries+t.deliveryCount*7 ≤ a.publicBase by omega) frame alpha top
  change LabelIndex.wordEnvelope a.alphabet (LabelIndex.inputWidth t (readings result)) < 2^W
  apply lt_of_le_of_lt _ envelope
  unfold LabelIndex.wordEnvelope
  gcongr

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicDenseReceipt
section
/-!
# The selected dense receipt and its saved physical successor on one circuit

A fixed Boolean circuit consumes the separate old pack rectangles and the
physical profile count guesses. Its chosen stage is fixed by the old wires
before any guessed count is read. On every accepted count tuple it produces
the full occupied public table of the actual saved dense successor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork ParseBatchSort
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

/-- The common stage is chosen using only the physical child tables. It
works for every word tuple on those same tables. -/
def NodeReads {lev d copies V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ}
    (level : lev+1=d+2*src.word) (hk : 0<copies)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*src.word))
    (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (x : Fin copies × (Fin E ⊕ Raw Data V E w w) → Bool)
    (f : Frame ((Fin copies × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
      (Result src.bins e d src.word copies V E seeds w)) : Prop :=
  let old := parallelName site
  let slot := parallelName row
  let physSeed := (seedLevel level).trans seed
  let hole := nextDummy e (raw child) slot (parallelDummy dummy) physSeed
  ∃ (L : Labels src.bins (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) src.word)
    (g : src.bins.DensePlacement child L ω slot m),
    let s := src.bins.densePlacedStep child L ω slot g
    src.bins.SampleDeviation child L ω hk src.motion ∧
    Nonempty (src.bins.DenseReceipt e child L ω slot s hk H ν src.mean src.motion src.record) ∧
    ∀ z : Words (Seed src.bins lev) e.count w → Bool,
      let y := f.eval (Sum.elim x z)
      (y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
      ∀ hist : s.Index e, (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
        (s.directory e old physSeed.toEmbedding hole hist).dense.Reads (src.bins.successorSites src.word e)
          (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) (y ∘ Sum.inl)

set_option maxHeartbeats 2100000 in
/-- Compile a complete measured combining node. All constants precede its
level, fan-in, name capacities, port type and count width. The same selected
dense receipt covers every accepted profile from this input. -/
theorem selectedReceipt_frames (hm : 0 < m) :
    ∃ P₀ cut : ℕ, ∃ front : FrontCosts, ∃ C p F s : ℕ, 0<P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (lev d copies : ℕ) (_ : src.floor ≤ lev) (_ : 1 ≤ d)
        (level : lev+1=d+2*src.word) (hk : 0<copies) (_ : cut ≤ lev+1+2*src.word)
        {Data : Type} [Fintype Data] (V E seeds W w : ℕ)
        (field : FieldBit (↥S) (Cube D) (lev+2*src.word+1) → Data)
        (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        let q := Fintype.card (Cube D)
        P₀ < 2^w → W < 2^w → packRunWidth vol P₀ copies W ≤ w →
        copies*V ≤ 2^w → seeds ≤ 2^w → siteCapacity e (copies*V) seeds ≤ 2^w → edgeCapacity e (copies*E) seeds ≤ 2^w →
        Nat.clog 2 (widthMultiplier e*(copies*W)+1) ≤ w →
        ∃ f : Frame ((Fin copies × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
          (Result src.bins e d src.word copies V E seeds w),
          (∀ T l, copies*E ≤ T → w ≤ Nat.clog 2 (T+1) → d+1 ≤ l →
            Nat.clog 2 (seeds+copies*E)+(Nat.clog 2 (Fintype.card src.bins.Bin)+keyWidth q (d+2*src.word))+w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ front.bound copies V E w (Fintype.card Data) (Fintype.card src.bins.types) q
              (lev+1) src.word vol T +
              ((1+copies*E*(C*(d+1)^p)+copies*E*Nat.clog 2 (Fintype.card src.bins.Bin)*(2*Fintype.card src.bins.Bin+1)+1) +
                seeds*((sitePattern (n := src.word) src.bins).bins+90*q*(d+2*src.word+1)) +
                (copies*V+copies*E+seeds+1)*F*l^s)) ∧
          ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*src.word))
            (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
            (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
            (x : Fin copies × (Fin E ⊕ Raw Data V E w w) → Bool),
            (∀ i, Catalog.PlacedAt S h (child i)) →
            (∀ i j, x (i,.inl j) = true ↔ j ∈ Set.range (row i)) →
            (∀ i, SegmentReady S (child i).pack.layout (site i) (row i) (dummy i) (child i).site field
              (child i).charged (fun j => x (i,.inr j))) →
            (∀ i, (∑ c, (child i).pack.layout.width c) ≤ W) →
            NodeReads src level hk seed child site row dummy x f := by
  obtain ⟨P₀,cut,cost,C,p,F,s,hP,build⟩ := selectedOperands_frames src hm
  refine ⟨P₀,cut,cost,C,p,F,s,hP,?_⟩
  intro P bits lev d copies hd hr level hk hc Data instData V E seeds W w field seed vol q den fit run fitV hn hs he wfits
  obtain ⟨_,f,_,_,size,sem⟩ := build (P:=P) (bits:=bits) lev d copies hd hr level hk hc
    V E seeds W w field seed den fit run fitV hn hs he wfits
  refine ⟨f,size,?_⟩
  intro child site row dummy x good present ready cap
  obtain ⟨L,ω,g,dev,receipt,_,output⟩ := sem child site row dummy x good present ready cap
  exact ⟨L,ω,g,dev,receipt,output⟩

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNamedReceipt
section
/-! # Installing the genuinely selected public pass on its assigned child states

The child's stored directory, exact pin assignment and measured tensor are
read together. One execution of the selector fixes the labels, samples and
sorted input before any histogram word. For each attained histogram the
saved dense physical pack and the actual kernel output satisfy the next
directory and catalog contracts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Packing Shortening StaticRows CombiningStep
open Epoch Catalog PreparedBins PublicDenseReceipt PublicSegments PublicParallel PublicDirectory
open PublicRelative ParseBatchSort BankCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)
    {lev d k V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ} {Extra : Type*}

/-- All named predecessor data of the selected kernel, including its immutable local payload. -/
abbrev Child := NamedState D P bits K (lev+2*src.word) V E (Fin E ⊕ Raw Data V E w w) Extra

/-- Raw boolean coordinates of the canonical histogram for the sorted physical stage. -/
noncomputable def word {I Bin : Type} [Fintype I] [Fintype Bin] {level old : ℕ}
    {child : Fin k → PlacedPack D P bits K I old} (stage : Stage m Bin level child)
    (room : ∀ a, stage.matched a < 2^w) (hist : stage.Index e) :
    Words ((I → Deck (level+1)) × Bin) e.count w → Bool :=
  let raw := ((branches e stage.matched room).symm hist).val
  fun z => raw z.1 z.2.1 z.2.2

/-- The selected histogram is recovered at every physical seed and term. -/
theorem word_value {I Bin : Type} [Fintype I] [Fintype Bin] {level old : ℕ}
    {child : Fin k → PlacedPack D P bits K I old} (stage : Stage m Bin level child)
    (room : ∀ a, stage.matched a < 2^w) (hist : stage.Index e) (a : (I → Deck (level+1)) × Bin) (t : Fin e.count) :
    (hist a).val t = value (fun j => word stage room hist (a,t,j)) := by
  let E := branches e stage.matched room
  let g := E.symm hist
  have hv := branches_count e stage.matched room g a t
  change (E g a).val t = _ at hv
  rw [show E g = hist from E.apply_symm_apply hist] at hv
  exact hv

omit [Field K] in
/-- Uniform room for the matched-size words at any installed physical step,
derived from the true expanded cable widths of its input children. -/
theorem room_of_total {I Bin : Type} [Fintype I] [Fintype Bin] {level old : ℕ}
    {child : Fin k → PlacedPack D P bits K I old} (stage : Stage m Bin level child)
    (hm : 0 < m) (W : ℕ) (widths : ∀ i, (∑ z, (child i).pack.layout.width z) ≤ W)
    (fits : k*W < 2^w) : ∀ a, stage.matched a < 2^w := by
  have total : (∑ c, (Normalized.raw child).layout.width c) ≤ k*W := by
    change (∑ c : Σ i, (child i).pack.layout.Edge, (child c.1).pack.layout.width c.2) ≤ _
    rw [Fintype.sum_sigma]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => widths i)
  intro a
  rw [Stage.matched_eq]
  apply (blocks_le_donor _ _ _ hm a).trans_lt
  rw [SeedIntervals.count_eq_sum]
  apply lt_of_le_of_lt _ (total.trans_lt fits)
  exact Finset.sum_le_sum fun z _ => by split <;> first | exact le_rfl | exact Nat.zero_le _

set_option maxHeartbeats 1500000 in
/-- Choose the certified stage at one fixed array of named inputs. The returned
flag and next directory work for all guesses at those very inputs, and each saved
state uses the actual output words. The closure and stage receipts refer to this
same chosen crossing, with the sparse row IDs of the actual child states. -/
theorem install_at_named (hm : 0 < m) (level : lev+1=d+2*src.word) (hk : 0<k)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin k → Child (src := src) (P := P) (bits := bits) (Data := Data)
      (lev := lev) (V := V) (E := E) (w := w) (Extra := Extra))
    (f : Frame ((Fin k × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (PublicDenseReceipt.Seed src.bins lev) e.count w)
      (PublicDenseReceipt.Result src.bins e d src.word k V E seeds w))
    (read : NodeReads src level hk seed (fun i => (child i).placed) (fun i => (child i).names.sites)
      (fun i => (child i).names.cables) (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) f)
    (W : ℕ) (widths : ∀ i, (∑ z, (child i).placed.pack.layout.width z) ≤ W) (fits : k*W < 2^w) :
    let input := fun i => (child i).placed
    let oldWords := fun z : Fin k × (Fin E ⊕ Raw Data V E w w) => (child z.1).words z.2
    let slot := parallelName (fun i => (child i).names.cables)
    ∃ (sel : src.SelectionAt (d := lev) rfl input hk) (stage : Stage m src.bins.Bin lev input)
      (names : ∀ hist : stage.Index e, Directory (stage.result e hist)
        (siteCapacity e (k*V) seeds) (edgeCapacity e (k*E) seeds)),
      src.ReceiptAt rfl input hk sel ⟨k*E,slot⟩ stage ∧
      (∀ hist, (names hist).sites = siteRows e stage.input (parallelName fun i => (child i).names.sites)
        ((seedLevel level).trans seed).toEmbedding) ∧
      (∀ hist z, ((names hist).cables z).val = stage.cableNumber e ((seedLevel level).trans seed).toEmbedding hist z) ∧
      ∃ room : ∀ a, stage.matched a < 2^w,
        (∀ z, f.eval (Sum.elim oldWords z) (.inr ()) = true ↔ Accepted e stage.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : stage.Index e,
          let dir := names hist
          let bits' := f.eval (Sum.elim oldWords (word stage room hist)) ∘ Sum.inl
          dir.dense.Reads (src.bins.successorSites src.word e)
            (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) bits' ∧
          PlacedAt (src.bins.successorSites src.word e) h ((stage.result e hist).dense dir.cables) := by
  intro input oldWords slot
  obtain ⟨L,ω,g,dev,⟨R⟩,run⟩ := read
  let stage := src.bins.densePlacedStep input L ω slot g
  let id := (seedLevel level).trans seed
  let dummy := nextDummy e (Normalized.raw input) slot (parallelDummy fun i => (child i).names.dummy) id
  let dir := stage.directory e (parallelName fun i => (child i).names.sites) id.toEmbedding dummy
  let sel : src.Selection input hk := ⟨L,ω,dev⟩
  let room := room_of_total stage hm W widths fits
  refine ⟨sel,stage,dir,⟨R⟩,fun _ => rfl,fun _ _ => rfl,room,fun z => (run z).1,?_⟩
  intro hist
  exact ⟨(run (word stage room hist)).2 hist (word_value stage room hist),
    (R.closure hist).dense (dir hist).cables⟩

set_option maxHeartbeats 1500000 in
/-- The selected histogram guard and saved geometric state on the literal predecessor pins. -/
theorem install_at (hm : 0 < m) (level : lev+1=d+2*src.word) (hk : 0<k)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin k → Child (src := src) (P := P) (bits := bits) (Data := Data)
      (lev := lev) (V := V) (E := E) (w := w) (Extra := Extra))
    (f : Frame ((Fin k × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (PublicDenseReceipt.Seed src.bins lev) e.count w)
      (PublicDenseReceipt.Result src.bins e d src.word k V E seeds w))
    (read : NodeReads src level hk seed (fun i => (child i).placed) (fun i => (child i).names.sites)
      (fun i => (child i).names.cables) (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) f)
    (W : ℕ) (widths : ∀ i, (∑ z, (child i).placed.pack.layout.width z) ≤ W) (fits : k*W < 2^w) :
    let input := fun i => (child i).placed
    let oldWords := fun z : Fin k × (Fin E ⊕ Raw Data V E w w) => (child z.1).words z.2
    let slot := parallelName (fun i => (child i).names.cables)
    ∃ (sel : src.SelectionAt (d := lev) rfl input hk) (stage : Stage m src.bins.Bin lev input)
      (names : ∀ hist : stage.Index e, Directory (stage.result e hist)
        (siteCapacity e (k*V) seeds) (edgeCapacity e (k*E) seeds)),
      src.ReceiptAt rfl input hk sel ⟨k*E,slot⟩ stage ∧
      ∃ room : ∀ a, stage.matched a < 2^w,
        (∀ z, f.eval (Sum.elim oldWords z) (.inr ()) = true ↔ Accepted e stage.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : stage.Index e,
          let dir := names hist
          let bits' := f.eval (Sum.elim oldWords (word stage room hist)) ∘ Sum.inl
          dir.dense.Reads (src.bins.successorSites src.word e)
            (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) bits' ∧
          PlacedAt (src.bins.successorSites src.word e) h ((stage.result e hist).dense dir.cables) := by
  obtain ⟨sel,stage,names,receipt,_,_,rest⟩ := install_at_named src hm level hk seed child f read W widths fits
  exact ⟨sel,stage,names,receipt,rest⟩

end PackedHistoryCircuit.Normalized.NamedReceipt

end BorderVNP
end Computability
end OAI
end
