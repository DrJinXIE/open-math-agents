-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0059
import OAI.Fused.B0332
import OAI.Fused.B0358
import OAI.Fused.B0153x2
import OAI.Fused.W0066
import OAI.Fused.B0236x0
import OAI.Fused.B0321x0
import OAI.Fused.W0008
import OAI.Fused.W0016
import OAI.Fused.W0031
import OAI.Fused.B0370x1

-- SOURCE OAI.Computability.BorderVNP.DiagonalJointPacketOccurrences
section
/-! # The global number of selected packet-vertex occurrences in the calibrated batch

Each vertex contributes at most one occurrence of a fixed gadget. The calibrated
physical packed-host volume bounds the number of vertices in all packets, including
packets belonging to other groups. This count fits the actual unsigned machine,
tally and private-multiplicity words simultaneously.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

/-- Each full packet has two vertices per unweighted padded incidence in its grouping
cut. Counting over all packets bounds the number of scalar occurrences globally. -/
theorem packet_vertex_card_le_padded (n d blocks width : ℕ) (hwidth : 0 < width) :
    Fintype.card (Packet n d blocks × Vertex (n+1)) ≤ 2*padded n d blocks width := by
  have count := packet_count n d blocks 1
  have weighted : padded n d blocks 1 ≤ padded n d blocks width := by
    unfold padded
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hwidth)
  rw [Fintype.card_prod,show Fintype.card (Vertex (n+1)) = 2^(n+1) by simp [Vertex,ZMod.card]]
  simpa only [Nat.mul_one,pow_succ,← Nat.mul_assoc,Nat.mul_comm 2] using
    Nat.mul_le_mul_right 2 (count.trans weighted)

/-- Rounding the true occupied volume to a uniform number of blocks is monotone
in the chosen total budget, including zero-sized allocations. -/
theorem blocksFor_mono {W X : ℝ} (le : W ≤ X) (width Z : ℕ) :
    blocksFor W width Z ≤ blocksFor X width Z :=
  Nat.ceil_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (by norm_num)) (by positivity))

end Cube.Physical

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ}

/-- At the actual §11.3 scales, the total number of possible packet-vertex
occurrences is at most `10*(r*n+1)^2`, and fits each of the three chosen words.
The native label budget is the product of the team count and the exterior volume. -/
theorem JointSchedule.eventually_packet_occurrences {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
        let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
        let count := Fintype.card (Packet cube.pred symbols blocks × Vertex (cube.pred+1))
        count ≤ 10*(r*n+1)^2 ∧ count < 2^b.physical.word n ∧
          count < 2^b.physical.tally n ∧ count < 2^b.physical.multBits n := by
  filter_upwards [b.eventually_placement cube 0,b.eventually_lengths 0,b.eventually_word_capacity 10 2,
    eventually_ge_atTop 1] with n placement lengths words hn
  intro r R ξ symbols W budget blocks count
  let Z := symbols ^ (cube.pred+1)
  let X := exterior ξ r n * R
  have room := placement.2.2.2.1
  change blocksFor (X:ℝ) (cube.h*cube.b) Z * (cube.h*cube.b) * Z^2 ≤ 5*X at room
  have mono : blocks ≤ blocksFor (X:ℝ) (cube.h*cube.b) Z := by
    apply blocksFor_mono
    simpa only [X,Nat.mul_comm R] using budget
  have pad : padded cube.pred (Cube.alphabet s.α n) blocks (cube.h*cube.b) ≤ 5*X :=
    (Nat.mul_le_mul_right (Z^2) (Nat.mul_le_mul_right (cube.h*cube.b) mono)).trans room
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have teams : R ≤ n := by
    have bound := lengths.teams.2
    have exp : 2*(s.α:ℝ) ≤ 1 := by linarith only [s.alpha_small]
    have tight := bound.trans (Real.rpow_le_rpow_of_exponent_le one exp)
    rw [Real.rpow_one] at tight
    exact_mod_cast tight
  have tau : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have xi : 0 ≤ ξ := div_nonneg tau.le (by norm_num)
  have lane : TeamScales.width n (1-ξ) ≤ n := by
    have exp : 1-ξ ≤ 1 := by linarith only [xi]
    have upper := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one exp)
    simpa [TeamScales.width] using upper
  have hr := stretch_one b.ρ n
  have nn : n ≤ r*n+1 := (Nat.le_mul_of_pos_left n hr).trans (Nat.le_succ _)
  have exteriorBound : exterior ξ r n ≤ r*n+1 := (Nat.mul_le_mul_left r lane).trans (Nat.le_succ _)
  have total : X ≤ (r*n+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul exteriorBound (teams.trans nn)
  have bounded : count ≤ 10*(r*n+1)^2 := calc
    count ≤ 2*padded cube.pred (Cube.alphabet s.α n) blocks (cube.h*cube.b) :=
      packet_vertex_card_le_padded _ _ _ _ cube.block_pos
    _ ≤ 2*(5*X) := Nat.mul_le_mul_left 2 pad
    _ ≤ 10*(r*n+1)^2 := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 10 total
  exact ⟨bounded,bounded.trans_lt words.2.2.1,bounded.trans_lt words.2.2.2.1,bounded.trans_lt words.2.2.2.2⟩

/-- Combine the calibrated global packet bound with the polynomial bound on the
expanded host records. This applies to each numbered path by its actual occurrence
inequality, and leaves the exponent and coefficients independent of the history. -/
theorem JointSchedule.eventually_payload_packet_capacity {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) d Q A B j) (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
        let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
        ∀ payload count : ℕ, payload ≤ C*(r*n+1)^k →
          count ≤ payload+Fintype.card (Packet cube.pred symbols blocks × Vertex (cube.pred+1)) →
          count ≤ (C+10)*(r*n+1)^(max k 2) ∧ count < 2^b.physical.word n ∧
            count < 2^b.physical.tally n ∧ count < 2^b.physical.multBits n := by
  filter_upwards [b.eventually_packet_occurrences cube,b.eventually_word_capacity (C+10) (max k 2)] with n packet cap
  intro r R ξ symbols W budget blocks payload count host paths
  have grow (k' : ℕ) (hh : k' ≤ max k 2) : (r*n+1)^k' ≤ (r*n+1)^(max k 2) :=
    Nat.pow_le_pow_right (by omega) hh
  have cubeRoom := (packet W budget).1.trans (Nat.mul_le_mul_left 10 (grow 2 (le_max_right ..)))
  have hostRoom := host.trans (Nat.mul_le_mul_left C (grow k (le_max_left ..)))
  have bound := paths.trans (Nat.add_le_add hostRoom cubeRoom)
  rw [← Nat.add_mul] at bound
  exact ⟨bound,bound.trans_lt cap.2.2.1,bound.trans_lt cap.2.2.2.1,bound.trans_lt cap.2.2.2.2⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalChosenTallyCapacity
section
/-! # All numerical inputs of the native residue reader on the selected schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized Branch ResidueIndex ResidueBox
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BigOperators

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ}

/-- Exact field widths required by the residue reader at one calibrated
length. The data are uniform over every subsequent matrix and path choice. -/
def ReaderTallyInputsAt {K : Type*} [Field K] (cube : FixedCube K)
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{u} scales (E+1) d Q A B j) (n : ℕ) : Prop :=
    ∀ k : ℕ, n = k+1 →
      let r := stretch b.ρ n
      let size := stretch b.σ n
      let R := b.physical.teamsPred n+1
      let h := pairedTableParameters (k+1) size
      let ξ := (scales.τ:ℝ)/5
      let symbols := Cube.alphabet scales.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
      let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
      ∀ (Gadget : Type) (deg : ℕ)
        (t : Tally (Fin R) (Fin h) Gadget (Nat.clog 2 (r*(2*k+1)+1)))
        (payload : ℕ), payload ≤ (r*n+1)^2 →
        (∀ g, (∑ team, t.counts team g) ≤ payload + Fintype.card (Packet cube.pred symbols blocks × Vertex (cube.pred+1))) →
        Fits (radius (batchDegree R h r k) deg) (parameterShift t.exponents) ∧
        (∀ i, t.exponents i < 2^b.physical.tally n) ∧
        (∀ g, (∑ team, t.counts team g) < 2^b.physical.multBits n) ∧
        (∀ g, (∑ team, t.counts team g) < 2^b.physical.tally n)

/-- All parameter powers and scalar multiplicities on one complete assigned row
fit the actual chart and machine fields. The threshold precedes the field chart,
history, payload, pin, and the matrix reader. The measured host and packet counts
refer to this row's own terminal layout. -/
theorem JointSchedule.eventually_reader_tally_inputs {K : Type*} [Field K] (cube : FixedCube K)
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{u} scales (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, ReaderTallyInputsAt cube b n := by
  filter_upwards [b.eventually_lengths 0,b.eventually_word_capacity 288 7,
    b.eventually_payload_packet_capacity cube 1 2,eventually_ge_atTop 1] with n length words capacity hn
  intro k eqn
  subst n
  intro r size R h ξ symbols W occupied blocks Gadget deg t payload measured multiplicities
  have hr := stretch_one b.ρ (k+1)
  have nn : k+1 ≤ r*(k+1)+1 := (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _)
  have sizeLe : size ≤ r := by
    have bound := length.replication
    have power := Nat.le_self_pow (by decide : (24:ℕ) ≠ 0) (k+1+size+2)
    exact (show size ≤ k+1+size+2 by omega).trans (power.trans bound)
  have teams : R ≤ k+1 := by
    have exp : 2*(scales.α:ℝ) ≤ 1 := by linarith only [scales.alpha_small]
    have one : 1 ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast hn
    have tight := length.teams.2.trans (Real.rpow_le_rpow_of_exponent_le one exp)
    rw [Real.rpow_one] at tight
    exact_mod_cast tight
  have hs : size ≤ r*(k+1)+1 := sizeLe.trans ((Nat.le_mul_of_pos_right _ hn).trans (Nat.le_succ _))
  have cap (g : Gadget) := capacity W occupied payload (∑ team, t.counts team g)
    (by simpa only [one_mul] using measured) (multiplicities g)
  exact ⟨t.assigned_shift deg,t.assigned_power_lt hr (teams.trans nn) hs words.2.2.2.1,
    fun g => (cap g).2.2.2,fun g => (cap g).2.2.1⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCubeDeclarationRoom
section
/-! # Capacity of the cube declaration on the calibrated physical layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

/-- The public declaration bound, including its reserved singleton slots, is
at most a fixed multiple of the actual padded volume. -/
theorem declarationCap_le_padded (n d blocks b h s : ℕ) (pos : 0 < h*b) :
    declarationCap n d blocks b h s ≤ (h*s+1)*padded n d blocks (h*b) := by
  have room := RoutingISA.CubeArena.declarationCap_le n d blocks b h s
  have unweighted : blocks*(d^(n+1))^2 ≤ padded n d blocks (h*b) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pos)
  calc
    _ ≤ _ := room
    _ ≤ padded n d blocks (h*b)*(h*s) + (d^(n+1))^2*(blocks*(h*b)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ unweighted) _
    _ = _ := by unfold padded; ring

end Cube.Physical

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ}

/-- The uniform block rounding used by the physical packet embedding gives
a polynomial bound on all padded slots and room for every declaration code,
including the exclusive endpoint used by the native word decoder. -/
theorem JointSchedule.eventually_declaration_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
        let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
        padded cube.pred symbols blocks (cube.h*cube.b) ≤ 5*(r*n+1)^2 ∧
          declarationCap cube.pred symbols blocks cube.b cube.h cube.width+1 < 2^b.physical.word n := by
  let C := (cube.h*cube.width+1)*5
  filter_upwards [b.eventually_placement cube 0,b.eventually_lengths 0,b.eventually_word_capacity (C+1) 2,
    eventually_ge_atTop 1] with n placement lengths words hn
  intro r R ξ symbols W budget blocks
  let Z := symbols^(cube.pred+1)
  let X := exterior ξ r n*R
  have room := placement.2.2.2.1
  change blocksFor (X:ℝ) (cube.h*cube.b) Z * (cube.h*cube.b) * Z^2 ≤ 5*X at room
  have mono : blocks ≤ blocksFor (X:ℝ) (cube.h*cube.b) Z := by
    apply blocksFor_mono
    simpa only [X,Nat.mul_comm R] using budget
  have pad : padded cube.pred symbols blocks (cube.h*cube.b) ≤ 5*X :=
    (Nat.mul_le_mul_right (Z^2) (Nat.mul_le_mul_right (cube.h*cube.b) mono)).trans room
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have teams : R ≤ n := by
    have upper := lengths.teams.2.trans (Real.rpow_le_rpow_of_exponent_le one
      (by linarith only [s.alpha_small] : 2*(s.α:ℝ) ≤ 1))
    rw [Real.rpow_one] at upper
    exact_mod_cast upper
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have lane : TeamScales.width n (1-ξ) ≤ n := by
    have exp : 1-ξ ≤ 1 := by dsimp only [ξ]; linarith only [τpos]
    have upper := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one exp)
    simpa [TeamScales.width] using upper
  have nn : n ≤ r*n+1 := (Nat.le_mul_of_pos_left n (stretch_one b.ρ n)).trans (Nat.le_succ _)
  have total : X ≤ (r*n+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul ((Nat.mul_le_mul_left r lane).trans (Nat.le_succ _)) (teams.trans nn)
  have bits := pad.trans (Nat.mul_le_mul_left 5 total)
  have cap := (declarationCap_le_padded cube.pred symbols blocks cube.b cube.h cube.width cube.block_pos).trans
    (Nat.mul_le_mul_left _ bits)
  have cap' : declarationCap cube.pred symbols blocks cube.b cube.h cube.width ≤ C*(r*n+1)^2 := by
    simpa only [C,Nat.mul_assoc] using cap
  have positive : 1 ≤ (r*n+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  refine ⟨bits,lt_of_le_of_lt ?_ words.2.2.1⟩
  simpa only [Nat.add_mul,Nat.one_mul] using Nat.add_le_add cap' positive

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointReader
section
/-! # The field chart, native reader and startup arena for the chosen schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP BurstRAM TeamScales TeamContraction.ProcessorSlots Filter
open scoped Classical

universe u v

variable {D m : ℕ} [NeZero D] {F : Type v} [Field F] {G : PaidIdentity F D m}
variable {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
variable {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- A single advice polynomial for all later ground fields, at the actual
number of teams, candidate size, batch and occurrence width. It covers all
the public words. Every fixed polynomial in the ceiling fits the batch. -/
theorem JointSchedule.reader_inputs (b : JointSchedule s E d Q A B j)
    {ι : Type} [Fintype ι] (aux : ι → F) (q : ℕ) [CharP F q] :
    ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
    (∀ C k : ℕ, ∀ᶠ n : ℕ in atTop, C*(f (adviceScale b.σ b.ρ n)+1)^k < stretch b.ρ n) ∧
    ∀ᶠ n : ℕ in atTop,
      let T := f (adviceScale b.σ b.ρ n)
      b.physical.word n ≤ T ∧ b.physical.tally n ≤ T ∧
      ∀ k, k+1 = n → ∀ ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)),
      ∀ (K : Type u) [Field K] [CharP K q],
        BorderApprox (k+1) (stretch b.σ n) (map (Int.castRingHom K) (Pstar (k+1))) →
        ∃ (R : CommonField G aux q k (stretch b.σ n) ord) (chart : AdvisedBranch R),
          ReaderInputs chart (b.physical.teamsPred n+1) (stretch b.ρ n) (b.physical.multBits n) T := by
  let amount n := b.physical.teamsPred n+1+b.physical.multBits n+b.physical.tally n+b.physical.word n
  obtain ⟨W,x,resource⟩ := b.physical.resources
  obtain ⟨f,hf,room,charts⟩ := eventually_reader_inputs.{u,v} q G aux b.sigma_pos b.sigma_rho amount resource
  refine ⟨f,hf,room,?_⟩
  filter_upwards [charts] with n hn
  obtain ⟨cap,supply⟩ := hn
  dsimp only [amount] at cap
  refine ⟨by omega,by omega,?_⟩
  intro k hk ord K fk char small
  exact supply k hk _ le_rfl _ (by dsimp only [amount]; omega) _ (by dsimp only [amount]; omega) ord K small

variable {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 4000 in
/-- A length threshold precedes every actual finite-field chart and its
chosen reader. Its encoded star and program, scalar staging clock, subtotals,
and workspace fit on the same sequence as the rounded shortening and parse. -/
theorem JointSchedule.eventually_reader_room (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k factor cut : ℕ)
    {pc μ g : ℕ} {Qstate Γ : Type} [Fintype Qstate]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Qstate Γ μ g) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let T := f (adviceScale b.σ b.ρ n)
      let H := b.physical
      let W := H.word n
      let R := H.teamsPred n+1
      LengthBudget b cut n ∧
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r (H.multBits n) (H.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k →
        (∀ base entry row col totals : ℕ, ∀ ext : Fin 81 → Word W,
          let packet := reader.nativePacket base entry row col totals ext
          factor*(packet.bits.length+jointBudget packet.bits.length W+reader.charge+1+
            R*((pairedTableParameters (l+1) size+Fintype.card (G.Entry ⊕ ι))*H.tally n)) < r) ∧
        ∀ (L : Routing.WireLayout R r (TeamScales.link ((s.τ:ℝ)/5) R n)) (depth : ℕ),
          0 < L.header → SiteGeometry P lib s.α ((s.τ:ℝ)/5) r n (H.teamsPred n) W depth →
          let arena := reader.startupArena (n := n) P lib (siteFree P lib s.α r W n)
            (TeamScales.link ((s.τ:ℝ)/5) R n) L.header
          reader.packetBitCount ≤ r ∧ arena.next < r*n ∧ arena.next+r*n < 2^W := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have hx : 0 < (s.τ:ℝ)/5 := by positivity
  have hxa : (s.τ:ℝ)/5 ≤ (s.α:ℝ) := by linarith [s.tau_small]
  filter_upwards [b.eventually_lengths cut,b.eventually_word_capacity 1 1,
    b.physical.eventually_nativePackets (G := G) (aux := aux) (q := q) f hf c k factor,
    b.physical.eventually_chosenArena (G := G) (aux := aux) (q := q) f hf c k hx hxa P lib]
    with n hn word packet arena
  refine ⟨hn,?_⟩
  intro l size ord common chart prime alg reader charge
  refine ⟨packet chart reader charge,?_⟩
  intro L depth hdr geo
  exact arena chart reader charge L depth hdr geo word.1

set_option maxRecDepth 4000 in
/-- The selected reader's exact bit count and startup arena also fit for any
fixed physical program table, in particular the timed private interpreter.
Its literal length includes that table's actual encoded prefix. -/
theorem JointSchedule.eventually_physical_arena (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ)
    {pc μ g : ℕ} {Qstate Γ : Type} [Fintype Qstate]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Qstate Γ μ g)
    (physical : UniversalMachine.Program) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let T := f (adviceScale b.σ b.ρ n)
      let W := b.physical.word n
      let R := b.physical.teamsPred n+1
      let link := b.physical.link n
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r (b.physical.multBits n) (b.physical.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k → ∀ header ≤ r*link,
        let free := FieldProcessor.freeWidth physical s.α 32 64 r W n
        let arena : StartupArena := ⟨R,r,TeamContraction.entryLiteral physical (W+1) n
          (prefixCapacity r 32 64 W n+1+free),link,header,reader.packetBitCount⟩
        reader.packetBitCount ≤ r ∧ arena.next < r*n ∧ arena.next+r*n < 2^W := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have hx : 0 < (s.τ:ℝ)/5 := by positivity
  have hxa : (s.τ:ℝ)/5 ≤ (s.α:ℝ) := by linarith [s.tau_small]
  filter_upwards [b.physical.eventually_nativePackets (G := G) (aux := aux) (q := q) f hf c k 1,
    (b.program.table P lib physical).stretched b.rho_omega.le,b.eventually_word_capacity 1 1,
    b.eventually_lengths 0,StartupArena.eventually_fits hx hxa,eventually_ge_atTop 1]
    with n pkt tables words sizes alloc hn
  intro r T W R link l size ord common chart prime alg reader charge header hheader free arena
  have geo := tables (b.physical.teamsPred n)
  have hfree : arena.literal = literal s.α n := geo.literalSize
  let loc : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have hp := pkt chart reader charge 0 0 0 0 0 loc.extension
  change 1*((reader.packetAt loc).bits.length+_+_+1+_) < r at hp
  rw [one_mul,reader.packetAt_length] at hp
  have copied : reader.packetBitCount ≤ r := by omega
  have big := sizes.teams.1
  have pos : 1 ≤ block ((s.τ:ℝ)/5) n := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (show 0 ≤ 1-(s.τ:ℝ)/5/3 by linarith [s.tau_small,s.alpha_small])
  have hlink : link = TeamScales.link ((s.τ:ℝ)/5) R n := by
    dsimp [link,R]
    rw [(b.sizes hn).1]
    rfl
  have hfit := alloc r R header reader.packetBitCount W (stretch_one ..) big
    (hlink ▸ hheader) (copied.trans (Nat.le_mul_of_pos_right _ pos)) words.1
  have eq : arena = (⟨R,r,literal s.α n,TeamScales.link ((s.τ:ℝ)/5) R n,
      header,reader.packetBitCount⟩ : StartupArena) := by
    change (⟨R,r,arena.literal,link,header,reader.packetBitCount⟩ : StartupArena) = _
    rw [hfree,hlink]
  exact ⟨copied,eq.symm ▸ hfit⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedProfileClock
section
/-! # The chosen reader and the reserved geometry circuit on the same team clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing VPVNP BurstRAM TeamScales TeamContraction TeamContraction.ProcessorSlots RoutingISA
open PackedHistoryCircuit.Normalized
open scoped Classical

universe u
variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

private theorem eventually_exterior_ticks {ξ : ℝ} (positive : 0 < ξ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, factor*exterior ξ r n ≤ ticks ξ r n := by
  filter_upwards [eventually_rpow_gap (show 1-ξ < 1-ξ/2 by linarith) factor] with n bound
  intro r
  apply Nat.le_floor
  have low := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1-ξ))
  change ((width n (1-ξ)):ℝ) ≤ _ at low
  simp only [exterior,Nat.cast_mul]
  calc
    _ = (r:ℝ)*((factor:ℝ)*(width n (1-ξ):ℝ)) := by ring
    _ ≤ (r:ℝ)*((factor:ℝ)*(n:ℝ)^(1-ξ)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg r)

/-- Any fixed share of the team clock pays for the real signed reader boot,
all broadcast comparisons, the full team pin scan and the geometry interpreter.
The measured geometry time includes the reserved, physically lowered gates. -/
theorem JointSchedule.eventually_signed_profile_clock (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (adv : ℕ → ℕ) (poly : PolynomiallyBounded adv) (c k factor : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let W := b.physical.word n
      let R := b.physical.teamsPred n+1
      let T := adv (adviceScale b.σ b.ρ n)
      let ξ := (s.τ:ℝ)/5
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField e aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r (b.physical.multBits n) (b.physical.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k →
        ∀ (loc : ReaderPlacement W) (f : BroadcastFrame) (frame geometry : ℕ), f.Fits W frame →
          f.processors = r → f.teams = R → f.link = link ξ R n →
          geometry ≤ r*width n (95/100:ℝ) →
          let p := reader.packetAt loc
          factor*(jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*literal s.α n)+1)+geometry)) ≤
            ticks ξ r n := by
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have hτ : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have gap : (s.τ:ℝ)/5 < (s.α:ℝ)/3 := by linarith [s.tau_small]
  filter_upwards [b.physical.eventually_nativePackets (G := e) (aux := aux) (q := q) adv poly c k 1,
    eventually_literals_le gap 17,eventually_exterior_ticks (show 0 < (s.τ:ℝ)/5 by positivity) (500*factor),
    eventually_ge_atTop 1] with n packets lits time hn
  intro r W R T ξ l size ord common chart _ _ reader charge loc f frame geometry fit procs teams peer geo p
  have jp := packets chart reader charge loc.valuation loc.entry loc.row loc.column loc.totals loc.extension
  change 1*(p.bits.length+jointBudget p.bits.length W+_+1+_) < r at jp
  have read := f.readTicks_le_exterior fit ξ n (teams ▸ peer)
  rw [procs,teams] at read
  have positive : 0 < link ξ R n := peer ▸ fit.width
  have count : R ≤ width n (1-ξ) := (Nat.div_pos_iff.mp positive).2
  have hr : 1 ≤ r := stretch_one ..
  have xr : r ≤ exterior ξ r n := Nat.le_mul_of_pos_right _ (by have : 1 ≤ R := Nat.succ_pos _; omega)
  have xt : R ≤ exterior ξ r n := count.trans (Nat.le_mul_of_pos_left _ hr)
  have once : 17*(r*literal s.α n) ≤ exterior ξ r n := by rw [← Nat.mul_assoc]; exact lits r
  have wg : width n (95/100:ℝ) ≤ width n (1-ξ) := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (by dsimp only [ξ]; linarith [s.tau_small,s.alpha_small]))
  have gc : geometry ≤ exterior ξ r n := geo.trans (Nat.mul_le_mul_left r wg)
  have fixed : pinSetup.slots ≤ 100 := by decide
  have bound : jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*literal s.α n)+1)+geometry)
      ≤ 500*exterior ξ r n := by omega
  calc
    _ ≤ factor*(500*exterior ξ r n) := Nat.mul_le_mul_left factor bound
    _ = (500*factor)*exterior ξ r n := by ring
    _ ≤ _ := time r

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomReader
section
/-! # The final reader and the unary source roster on the selected schedule

The selected board has one physical query bit per pin or subtotal digit and
one free input per finite-field guess. The packet bound also charges the
entire rectangular subtotal roster across all teams. This supplies a
length-only bound on all unary source slots even before choosing any path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueEntryInput ResidueRates ResiduePins DiagonalResidueRAM
open VPVNP VPVNP.BurstRAM TeamScales TeamContraction.ProcessorSlots Filter
open scoped Classical

variable {F : Type*} [Field F] {D m : ℕ} {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q l size : ℕ}
    {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField G aux q l size ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]

variable {R r W pin : ℕ}

local notation "par" => pairedTableParameters (l+1) size
local notation "labels" => Fintype.card (G.Entry ⊕ ι)
local notation "query" => Board.Physical par pin W (G.Entry ⊕ ι)
local notation "guesses" reader => Guess (Fin par) (ChosenReader.gridRank reader)
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p)


/-- The combined physical input, private guess, gate and machine word counts
are bounded by the charge of this particular chosen board circuit. -/
theorem ChosenReader.dimensions_le_charge (reader : ChosenReader chart R r W W W pin) :
    Fintype.card query + Fintype.card (guesses reader) + reader.gates + W ≤ reader.charge := by
  let x : ReaderSizes := ⟨par,adviceGateBudget (2*(l+1)) l size,labels,W,pin,W,
    Module.finrank (ZMod common.p) chart.E,reader.gridRank,W,common.p,common.p^reader.power,
    chart.pinRadius R r,(common.p^reader.power-1)*chart.degreeSum,reader.gridCard⟩
  have u : Fintype.card query = x.publicBits := by simp [Board.Physical,ReaderSizes.publicBits,x]
  have v : Fintype.card (guesses reader) = x.guessBits := by
    simp [ReaderSizes.guessBits,ResidueEntryBudget.guessWidth,x]
  rw [u,v]
  change x.publicBits+x.guessBits+reader.gates+x.word ≤ x.stagedCharge reader.gates
  have square := Nat.le_self_pow (by decide : 2 ≠ 0) (x.publicBits+x.guessBits+reader.gates+x.word+1)
  dsimp only [ReaderSizes.stagedCharge]
  omega

/-- Bounds for the source records, actual scalar RAM dimensions and circuit
literal, expressed in one scale used by the signed arena. -/
structure ChosenReader.PhysicalRoom (reader : ChosenReader chart (R+1) r W W W pin) (ceiling : ℕ) : Prop where
  parameters : par ≤ ceiling
  gadgets : labels ≤ ceiling
  word : W ≤ ceiling
  queryBits : Fintype.card query ≤ ceiling
  choiceBits : Fintype.card (guesses reader) ≤ ceiling
  gates : reader.gates ≤ ceiling
  pinBits : (par+2)*pin ≤ ceiling
  packet : reader.packetBitCount ≤ ceiling
  exponentWidth : Nat.clog 2 (r*(2*l+1)+1) ≤ W
  powerSlots : (R+1)*(par*Nat.clog 2 (r*(2*l+1)+1)) ≤ ceiling

/-- The finite type of weighted occurrences is the real batch, parameter
and binary-digit product counted in the source roster. -/
theorem ChosenReader.PhysicalRoom.power_card {reader : ChosenReader chart (R+1) r W W W pin} {C : ℕ}
    (room : reader.PhysicalRoom C) :
    Fintype.card (CellEntries.PowerSlot (Fin (R+1)) (Fin par) (Nat.clog 2 (r*(2*l+1)+1))) ≤ C := by
  simpa only [CellEntries.PowerSlot,Fintype.card_prod,Fintype.card_fin] using room.powerSlots

variable [NeZero D] {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
    {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- A single length threshold gives the final signed allocator its linear
ceiling, uniformly before the field chart, scalar circuit, word operands,
and assigned term are chosen. The startup packet and the whole unary roster
in fact each fit within the batch itself. -/
theorem JointSchedule.eventually_reader_physical_room (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n = l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let T := f (adviceScale b.σ b.ρ n)
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r W W W (T+6)),
        reader.charge ≤ c*(T+1)^k →
          reader.PhysicalRoom (r*n+1) ∧ reader.packetBitCount < r ∧
          R*(pairedTableParameters (l+1) size*Nat.clog 2 (r*(2*l+1)+1)) < r := by
  filter_upwards [b.physical.eventually_nativePackets (G:=G) (aux:=aux) (q:=q) f hf c k 1,
    b.eventually_word_capacity 1 1] with n packets words
  intro l eqn
  subst n
  intro r R W T size ord common chart prime alg reader bound
  let h := pairedTableParameters (l+1) size
  let u := Fintype.card (Board.Physical h (T+6) W (G.Entry ⊕ ι))
  let width := Nat.clog 2 (r*(2*l+1)+1)
  let loc : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have paid := packets chart reader bound 0 0 0 0 0 loc.extension
  change 1*((reader.packetAt loc).bits.length+_+reader.charge+1+R*((h+labels)*W)) < r at paid
  rw [one_mul,reader.packetAt_length] at paid
  have costs := reader.dimensions_le_charge
  have hr := stretch_one b.ρ (l+1)
  have rn : r ≤ r*(l+1)+1 := (Nat.le_mul_of_pos_right r (Nat.succ_pos l)).trans (Nat.le_succ _)
  have wpos : 0 < W := by
    have cap : 1*(r*(l+1)+1)^1 < 2^W := words.2.2.1
    by_contra! bad
    rw [show W=0 by omega] at cap
    simp at cap
  have hw : width ≤ W := by
    apply LE.le.trans _ words.1
    rw [Shortening.PublicCapacity.public_logWidth]
    apply Nat.clog_mono_right
    change r*(2*l+1)+1 ≤ 2*(l+1)*r
    have pos : 1 ≤ r := hr
    nlinarith only [pos]
  have rect : R*(h*width) ≤ R*((h+labels)*W) :=
    Nat.mul_le_mul_left R (Nat.mul_le_mul (Nat.le_add_right ..) hw)
  have slots : R*(h*width) < r := by omega
  have us : u = 2*((h+2)*(T+6))+(h+labels)*W := by simp [u]
  have dims : h+labels ≤ u := (Nat.le_mul_of_pos_right _ wpos).trans (us ▸ Nat.le_add_left ..)
  change u + _ + reader.gates + W ≤ reader.charge at costs
  refine ⟨⟨?_,?_,?_,show u ≤ _ by omega,?_,?_,show (h+2)*(T+6) ≤ _ by omega,?_,hw,slots.le.trans rn⟩,?_,slots⟩
  all_goals omega

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTimedArenaSchedule
section
/-! # The selected residue reader's two native modes on the calibrated schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM TeamScales TeamContraction TeamContraction.ProcessorSlots
open Branch Crossing MvPolynomial RoutingISA RoutingISA.Evaluator TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {G : PaidIdentity F D m}
variable {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
variable {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}
variable {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 4500 in
/-- On the true joint length sequence, the selected residue reader's packet and
the ordinary scalar bank fit on every team. Its sewn contraction therefore has
exactly the reference and positive evaluator terms, simultaneously for every chart,
placement of the remaining evaluator fields, private site descriptions and live pin. -/
theorem JointSchedule.eventually_chosen_packet_modes (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ)
    {Qstate Γ : Type} [Fintype Qstate] {μ g : ℕ} (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → Macro Qstate Γ μ g) (mark : Fin 8 → Γ) (distinct : ∀ i, (lib i).alphabet.blank ≠ mark i) :
    let P := (withStartup eval).program
    let physical := TimedProcessor.machine P lib mark
    let ξ := (s.τ:ℝ)/5
    ∀ᶠ t : ℕ in atTop, let n := t+1
      let r := stretch b.ρ n
      let H := b.physical
      let W := H.word n
      let R := H.teamsPred n
      let T := f (adviceScale b.σ b.ρ n)
      let e := Wires.sortExponent (block ξ n)
      ∃ geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e,
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r (H.multBits n) (H.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k → ∀ (L : Routing.WireLayout (R+1) r (H.link n)), 0 < L.header →
        let free := freeWidth physical s.α 32 64 r W n
        let arena := programArena physical R r W n free (link ξ (R+1) n) L.header reader.packetBitCount
        ∀ (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word W),
          AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount
            (fun u => reader.packetAt (ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u))) := by
  intro P physical ξ
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have positive : 0 < ξ := by dsimp [ξ]; positivity
  have small : ξ ≤ 1 := by dsimp [ξ]; linarith [s.tau_small,s.alpha_small]
  have eta : 2*(s.α:ℝ) ≤ 1-ξ := by dsimp [ξ]; linarith [s.tau_small,s.alpha_small]
  filter_upwards [eventually_modes_of_geometry positive small eta eval he lib mark distinct,
    (tendsto_add_atTop_nat 1).eventually ((b.program.table P lib physical).stretched b.rho_omega.le),
    (tendsto_add_atTop_nat 1).eventually (b.eventually_lengths 0),
    (tendsto_add_atTop_nat 1).eventually (b.eventually_physical_arena (G:=G) (aux:=aux) (q:=q) f hf c k P lib physical)]
    with t modes tables sizes room
  intro n r H W R T e
  have hn : 1 ≤ n := Nat.succ_pos t
  have teamBound : R+1 ≤ width n (2*(s.α:ℝ)) := Nat.le_floor sizes.teams.2
  have linkEq : H.link n = link ξ (R+1) n := by
    dsimp only [H,R,ξ]
    rw [(b.sizes hn).1]
    rfl
  have geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e := tables R
  have identity := modes s.α R r W e (stretch_one ..) teamBound geo
  refine ⟨geo,?_⟩
  intro l size ord common chart prime alg reader charge L hdr free arena valuation entry totals extension
  have three := L.three
  let edge : Routing.Block (R+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have hcap : L.header ≤ r*H.link n := by have := L.fits edge; omega
  obtain ⟨copies,_,ceiling⟩ := room chart reader charge L.header hcap
  have allocated : arena.next+r*n < 2^W := by
    dsimp only [arena,programArena]
    rw [←linkEq]
    exact ceiling
  exact identity.allocated eval lib mark geo L.header reader.packetBitCount _
    three hdr (linkEq ▸ hcap) (fun u => (reader.packetAt_length _).le) copies
    ((Nat.le_add_right arena.next (r*n)).trans_lt allocated)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTimedArenaChecks
section
/-! # Both modes and the complete malformed-exterior test for the selected reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM TeamScales TeamContraction TeamContraction.ProcessorSlots
open Branch Crossing MvPolynomial RoutingISA RoutingISA.Evaluator TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {G : PaidIdentity F D m}
variable {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
variable {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}
variable {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 4500 in
/-- On the true joint length sequence, the selected residue reader's packet and
the ordinary scalar bank fit on every team. Its sewn contraction therefore has
exactly the reference and positive evaluator terms, simultaneously for every chart,
placement of the remaining evaluator fields, private site descriptions and live pin. -/
theorem JointSchedule.eventually_chosen_packet_checks (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ)
    {Qstate Γ : Type} [Fintype Qstate] {μ g : ℕ} (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → Macro Qstate Γ μ g) (mark : Fin 8 → Γ) (distinct : ∀ i, (lib i).alphabet.blank ≠ mark i) :
    let P := (withStartup eval).program
    let physical := TimedProcessor.machine P lib mark
    let ξ := (s.τ:ℝ)/5
    ∀ᶠ t : ℕ in atTop, let n := t+1
      let r := stretch b.ρ n
      let H := b.physical
      let W := H.word n
      let R := H.teamsPred n
      let T := f (adviceScale b.σ b.ρ n)
      let e := Wires.sortExponent (block ξ n)
      ∃ geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e,
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r (H.multBits n) (H.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k → ∀ (L : Routing.WireLayout (R+1) r (H.link n)), 0 < L.header →
        let free := freeWidth physical s.α 32 64 r W n
        let arena := programArena physical R r W n free (link ξ (R+1) n) L.header reader.packetBitCount
        ∀ (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word W),
          let pack := fun u => reader.packetAt (ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u))
          AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount pack ∧
          AllocatedPacketReady eval lib mark geo L.header reader.packetBitCount pack ∧
          AllocatedPacketRejects eval lib mark geo L.header reader.packetBitCount pack := by
  intro P physical ξ
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have positive : 0 < ξ := by dsimp [ξ]; positivity
  have small : ξ ≤ 1 := by dsimp [ξ]; linarith [s.tau_small,s.alpha_small]
  have eta : 2*(s.α:ℝ) ≤ 1-ξ := by dsimp [ξ]; linarith [s.tau_small,s.alpha_small]
  filter_upwards [b.eventually_chosen_packet_modes (aux:=aux) (q:=q) f hf c k eval he lib mark distinct,
    (tendsto_add_atTop_nat 1).eventually (eventually_allocatedPacketReady eval lib mark positive small eta),
    (tendsto_add_atTop_nat 1).eventually (b.eventually_lengths 0),
    (tendsto_add_atTop_nat 1).eventually (b.eventually_physical_arena (G:=G) (aux:=aux) (q:=q) f hf c k P lib physical)]
    with t offered checks sizes room
  intro n r H W R T e
  have hn : 1 ≤ n := Nat.succ_pos t
  have linkEq : H.link n = link ξ (R+1) n := by
    dsimp only [H,R,ξ]
    rw [(b.sizes hn).1]
    rfl
  obtain ⟨geo,modes⟩ := offered
  refine ⟨geo,?_⟩
  intro l size ord common chart prime alg reader charge L hdr free arena valuation entry totals extension pack
  have identity := modes chart reader charge L hdr valuation entry totals extension
  have three := L.three
  let edge : Routing.Block (R+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have hcap : L.header ≤ r*H.link n := by have := L.fits edge; omega
  obtain ⟨copies,_,ceiling⟩ := room chart reader charge L.header hcap
  have allocated : arena.next+r*n < 2^W := by
    dsimp only [arena,programArena]
    rw [←linkEq]
    exact ceiling
  have ready := checks geo L.header reader.packetBitCount pack three sizes.teams.2 hdr
    (linkEq ▸ hcap) (fun u => (reader.packetAt_length _).le) copies
    ((Nat.le_add_right arena.next (r*n)).trans_lt allocated)
  exact ⟨identity,ready,ready.rejects eval lib mark geo L.header reader.packetBitCount pack he⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
section
/-! # The broadcast-mode identity on the chosen reader's joint literal itself -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite
open Branch Crossing MvPolynomial TeamContraction TeamContraction.ProcessorSlots
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {common : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch common} [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
variable {R r mult tally w pins n e m g : ℕ} {Q Γ : Type} [Fintype Q] {α ξ : ℝ}
variable (reader : ChosenReader chart (R+1) r mult tally w pins)
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
local notation "P" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine P lib mark
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pins
local notation "l" => link ξ (R+1) n
local notation "a" => freeWidth physical α 32 64 r w n
local notation "off" => adviceOffsetWith physical r 32 64 w n
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1) 64 32 α ξ r n R w e)
variable (L : Routing.WireLayout (R+1) r (link ξ (R+1) n))
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a l L.header
variable (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
local notation "place" => fun u : Fin (R+1) => ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "pack" => fun u : Fin (R+1) => reader.packetAt (place u)
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1800000 in
/-- The site's actual startup data, including the two boot/geometry stripes and the
private half-literal of the stored directory, is the very wiring in the native mode sum. -/
theorem ChosenReader.sewn_startup_modes (modes : AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount pack)
    (extra : Fin (R+1) → Arg → Word w) (regs : Fin (R+1) → Bank w)
    (advice : Fin (R+1) → Fin r → Bool) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (pin : Fin indexWidth → Bool) :
    let S := TimedProcessor.scaleData P lib mark geo extra regs advice free
    let T := reader.startupSitesWith physical P S place geo.fits D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical P T indexWidth l n e geo.fits
    let args := fun u => (arena).unitAddresses off (pack u)
    signedContraction G.slot pin =
      (if pin=(pack 0).reference then 1 else 0) +
      ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        T.publicWords T.registers args pin (ticks ξ r n) (TeamScales.width n (1/2)) (n^25) ext u := by
  intro S T G args
  have banks : (fun u => (reader.siteOperandsWith physical P S place geo.fits L.header u).bank (extra u)) =
      fun u => ((arena).operands u off (pack u)).bank (extra u) := by
    funext u
    rw [reader.siteOperands_arenaWith physical P S geo.fits valuation entry totals extension L u]
  let pub := fun u => ((arena).operands u off (pack u)).bank (extra u)
  have publicEq : T.publicWords = pub := banks
  let chosen := TimedProcessor.scaleData P lib mark geo pub regs (fun _ _ => false) T.free
  have same : T = chosen.withPacket pack :=
    congrArg (fun words => { T with publicWords := words }) publicEq
  rw [show G = wiringWith physical P (chosen.withPacket pack) indexWidth l n e geo.fits from
    congrArg (fun data => wiringWith physical P data indexWidth l n e geo.fits) same,publicEq]
  exact modes extra regs T.free pin

set_option maxRecDepth 3500 in
/-- On precisely the same jointly installed site, every packet fits and its unit
time is charged. The positive product vanishes for each malformed exterior wire. -/
theorem ChosenReader.sewn_startup_checks
    (ready : AllocatedPacketReady eval lib mark geo L.header reader.packetBitCount pack)
    (rejects : AllocatedPacketRejects eval lib mark geo L.header reader.packetBitCount pack)
    (extra : Fin (R+1) → Arg → Word w) (regs : Fin (R+1) → Bank w)
    (advice : Fin (R+1) → Fin r → Bool) (free : Fin (R+1) → Fin r → Fin a → Bool) :
    let S := TimedProcessor.scaleData P lib mark geo extra regs advice free
    let T := reader.startupSitesWith physical P S place geo.fits D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical P T indexWidth l n e geo.fits
    let args := fun u => (arena).unitAddresses off (pack u)
    (∀ u, let addr := args u
      addr.Fitted G u (pack u) (T.publicWords u) off ∧
      packetUnitBudget addr.advice.count w (G.transferFrame u addr.header addr.dst)
        (G.pinLayout u addr.ibase addr.hbase addr.starbase) ≤ T.limit.val) ∧
    ∀ (pin : Fin indexWidth → Bool) ext, ¬ PositiveExterior G args pin w ext →
      (∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        T.publicWords T.registers args pin T.limit.val T.burst.val (n^25) ext u) = 0 := by
  intro S T G args
  have words : T.publicWords = fun u => ((arena).operands u off (pack u)).bank (extra u) := by
    funext u
    change (reader.siteOperandsWith physical P S place geo.fits L.header u).bank (extra u) = _
    rw [reader.siteOperands_arenaWith physical P S geo.fits valuation entry totals extension L u]
  refine ⟨?_,rejects T extra words rfl⟩
  intro u
  rw [words]
  exact ready T extra u

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFixedSignedSites
section
/-! # The single signed site table for a fixed shortening and prime-field cube -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM Branch Crossing TeamScales TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine TeamSite Filter _root_.OAI.Computability.BorderVNP.Cube
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {D m : ℕ} {F K : Type*} [Field F] [Field K] (G : PaidIdentity F D m) (cube : FixedCube K)

local notation "entries" => TableEntry cube.pred cube.b cube.h cube.copies cube.width

/-- Number each scalar position in the shared reader's own coordinate order. -/
noncomputable def FixedCube.scalarNumber : G.Entry ⊕ entries ↪ ℕ :=
  (Fintype.equivFin (G.Entry ⊕ entries)).toEmbedding.trans Fin.valEmbedding

/-- Literal table of cube scalar IDs used by the native packet and tally operations. -/
noncomputable def FixedCube.cubeID (v : entries) : ℕ := cube.scalarNumber G (Sum.inr v)

/-- Original shortening and cube entries always address separate scalar words,
including when their field values are equal or vanish. -/
theorem FixedCube.paid_ne_cube (i : G.Entry) (v : entries) :
    cube.scalarNumber G (.inl i) ≠ cube.cubeID G v := by
  intro h
  have eq := (cube.scalarNumber G).injective h
  cases eq

/-- The universal machine's actual finite program. Its only private routine
restores the occupied external spans, translates the original directory and
executes its checks. Its physical timer covers every malformed input too.
This table is fixed before the length, possible border circuit, or field chart. -/
noncomputable def FixedCube.signedSiteProgram : UniversalMachine.Program :=
  TimedProcessor.machine (signedProgram (cube.cubeID G)).program
    (siteLibrary SparseExterior.driver) (fun _ => some false)

/-- Joint startup, address and exterior-rejection checks on a single length
for the actual sparse signed site program. -/
def SignedSitesAt [NeZero D]
    {S : PackedHistoryCircuit.Normalized.SiteSchedule G} {extra E d Q A B j : ℕ}
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule s (E+1) d Q A B j)
    (φ : K →+* F) (q : ℕ) (f : ℕ → ℕ) (c k n : ℕ) : Prop :=
    let eval := signedBody (cube.cubeID G)
    let lib := siteLibrary SparseExterior.driver
    let mark : Fin 8 → Option Bool := fun _ => some false
    let physical := cube.signedSiteProgram G
    let ξ := (s.τ:ℝ)/5
    let r := stretch b.ρ n
    let H := b.physical
    let W := H.word n
    let R := H.teamsPred n
    let T := f (adviceScale b.σ b.ρ n)
    let e := Wires.sortExponent (block ξ n)
    ∃ geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e,
    ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
      {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
      [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
      (reader : ChosenReader chart (R+1) r (H.multBits n) (H.tally n) W (T+6)),
      reader.charge ≤ c*(T+1)^k → ∀ (L : Routing.WireLayout (R+1) r (H.link n)), 0 < L.header →
      let free := freeWidth physical s.α 32 64 r W n
      let arena := programArena physical R r W n free (link ξ (R+1) n) L.header reader.packetBitCount
      ∀ (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word W),
        let pack := fun u => reader.packetAt (ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u))
        AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount pack ∧
        AllocatedPacketReady eval lib mark geo L.header reader.packetBitCount pack ∧
        AllocatedPacketRejects eval lib mark geo L.header reader.packetBitCount pack

set_option maxRecDepth 4500 in
/-- All sufficiently large lengths simultaneously support the genuine fixed
signed program, sparse private library and both checked startup modes.
The uniform cutoff precedes the common advice field and every later reader. -/
theorem JointSchedule.eventually_fixed_signed_sites [NeZero D]
    {S : PackedHistoryCircuit.Normalized.SiteSchedule G} {extra E d Q A B j : ℕ}
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule s (E+1) d Q A B j)
    (φ : K →+* F) (q : ℕ) (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ t : ℕ in atTop, SignedSitesAt G cube b φ q f c k (t+1) := by
  exact b.eventually_chosen_packet_checks (G := G) (aux := φ ∘ cube.table) (q := q) f hf c k
    (signedBody (cube.cubeID G)) (signedBody_withoutAccept _) (siteLibrary SparseExterior.driver)
    (fun _ => some false) (fun _ => (by decide : (none : Option Bool) ≠ some false))

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedDeploymentBase
section
/-! # The signed processor's initial ordinary operands before any public profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM Crossing TeamScales TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine TeamSite Packing.RoutingOutputs
open PackedHistoryCircuit
open FieldProcessor (Scale freeWidth)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

variable {D m : ℕ} {F K : Type} [Field F] [Field K] (paid : PaidIdentity F D m) (cube : FixedCube K)
    {n R r w ec : ℕ} {α ξ : ℝ}
    (geo : Scale (cube.signedSiteProgram paid) ((withStartup (signedBody (cube.cubeID paid))).slots+1)
      64 32 α ξ r n R w ec)
    (A : StartupArena) (task : SignedTaskArena.Layout) (origin inputs guesses gates : ℕ)
local notation "siteProgram" => Code.program (signedProgram (cube.cubeID paid))
local notation "lib" => siteLibrary SparseExterior.driver
local notation "clockMark" => fun _ : Fin 8 => some false

/-- Every team starts with the original fixed timed program, its true input
and gate ranges, empty registers, and the same reserved geometry output.
The startup literal subsequently supplies each team's field and reference packet. -/
noncomputable def FixedCube.signedTaskData :
    SiteData R r 64 32 w (freeWidth (cube.signedSiteProgram paid) α 32 64 r w n) :=
  TimedProcessor.scaleData siteProgram lib clockMark geo
    (fun _ => task.ordinary A origin 0 inputs guesses gates (fun _ => 0))
    (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)

local notation "data" => cube.signedTaskData paid geo A task origin inputs guesses gates
local notation "blank" => TimedProcessor.scaleData siteProgram lib clockMark geo
  (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)

/-- This is the signed task overlay used by the lead reader and private calls.
The time and private burst limits are the selected physical integers. -/
theorem FixedCube.signedTaskData_actual :
    data = SignedTaskArena.withOrdinary blank (fun _ => task) A (fun _ => origin) (fun _ => 0)
      (fun _ => inputs) (fun _ => guesses) (fun _ => gates) ∧
    (data).limit.val = ticks ξ r n ∧ (data).burst.val = TeamScales.width n (1/2:ℝ) :=
  ⟨rfl,rfl,rfl⟩

/-- The same ordinary boot operands select the actual geometry's cable array
and its demand stream, as well as the residue circuit's entry word. -/
theorem FixedCube.signedTaskData_publication (u : Fin (R+1)) :
    (data).publicWords u = core (withDemandBase
      (task.routeBank A.frame (fun j : Arg => if j = 20 then TeamTapeInputEmit.word w (task.entry w inputs guesses gates) else 0)) A.next)
      origin task.cube.cables task.cube.cells := by
  funext j
  fin_cases j <;> rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end
