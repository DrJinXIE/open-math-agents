-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0045
import OAI.Fused.W0026b
import OAI.Fused.W0004
import OAI.Fused.W0049
import OAI.Fused.W0024
import OAI.Fused.W0029
import OAI.Fused.W0044
import OAI.Fused.B0268x0
import OAI.Fused.W0008
import OAI.Fused.W0056
import OAI.Fused.B0325
import OAI.Fused.W0050
import OAI.Fused.W0046
import OAI.Fused.B0287x2
import OAI.Fused.B0256

-- SOURCE OAI.Computability.BorderVNP.DiagonalFlattenTagModels
section
/-! # Physical birth-tag predicates on the terminal flattened copy and port order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Shortening Shortening.Adaptive Diagonal.CellEntries Diagonal.ExternalSew
open PackedHistoryCircuit.Normalized
open scoped Classical

variable {k D M np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type}
    (b : ℕ) [Fintype (Port k P b)] (p : Pack D (Port k P b) (width bits k b) (Entry Param Gadget))
    (rows : p.layout.Edge ↪ Fin M) (port : Port k P b ↪ Fin np) (progs : Site.Programs p.layout)
    (number : Gadget ↪ ℕ) (pred : p.layout.Site → (ℕ → Bool) → Prop)

/-- Flattening the labels of a tagged pack preserves every original
private-work predicate and tagged observation, on the exact final
copy-major physical port rows. -/
theorem TagModels.flatten (old : TagModels p.layout rows port progs p.table number pred) :
    let L := flattenPack b p
    TagModels L.layout rows (Flat.portRows b port)
      (fun v => (progs v).castWidth (Flat.incoming_eq b p v).symm) L.table number pred := by
  intro L v z x
  let prog := progs v
  have each (i : Fin prog.program.incoming) := flat_inputWords b p rows port v z x (Fin.cast prog.size i)
  exact (congrArg (fun w => Nonempty (Site.TagRead prog.birth (prog.retention.readInput w)
    (fun g => pred v (extendWork g)) (L.table v z x) number)) (funext each)).mpr (old v _ _)

/-- Reindexing the original predicate by an equivalence is ordinary
function composition with its inverse on the original site. -/
theorem carryPred_equiv {A B : Type*} (e : A ≃ B) (p : B → (ℕ → Bool) → Prop) :
    carryPred e.symm.toEmbedding p = p ∘ e := by
  funext a w
  have h := carryPred_old e.symm.toEmbedding p (e a) w
  exact propext (by simpa only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply,Function.comp_apply] using h)

variable {m steps : ℕ} [NeZero D] {I K : Type} [Fintype I] [Field K]
    {A : ℕ → Type*} {B : Fin steps → Type} [∀ j, Fintype (B j)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (save : DenseReplay.Saved F)
    (flat : Fin (k^steps) → A 0) (q : (F.system.histories steps le_rfl (leavesEquiv k _ steps flat)).Index)

omit [Fintype P] in
/-- The nested carried predicate on a terminal histogram is exactly the
one carried by the genuine retained-site injection from the flat leaf
array. This equality also covers nonoriginal sites. -/
theorem carryPred_normalizedHosts
    (pred : (parallelPacks fun i => (view 0 (flat i)).pack).layout.Site → (ℕ → Bool) → Prop) :
    carryPred (normalizedAncestry F save steps le_rfl (leavesEquiv k _ steps flat) q).site
      (pred ∘ originalNames (fun z => (view 0 z).pack) steps flat) =
    carryPred (normalizedHosts F save flat q).site pred := by
  let orig := originalNames (fun z => (view 0 z).pack) steps flat
  let kept := (normalizedAncestry F save steps le_rfl (leavesEquiv k _ steps flat) q).site
  change carryPred kept (pred ∘ orig) = carryPred (orig.symm.toEmbedding.trans kept) pred
  rw [←carryPred_equiv orig pred,carryPred_trans]

end Packing.Inherited.Site.Programs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTagSubdivision
section
/-! # Tagged observations through the true endpoint subdivision and relay programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing Diagonal.CellEntries Diagonal.ExternalSew Site.Programs
open scoped Classical

variable {D ne nn np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}
  (N : Network D P bits) (route : N.WireRoutes) (oldID : N.Edge ↪ Fin ne)
  (newID : (N.subdivide route).Edge ↪ Fin nn) (portID : P ↪ Fin np) (prior : Site.Programs N)
  (tags : N.Tables (Entry Param Gadget)) (num : Gadget ↪ ℕ) (pred : N.Site → (ℕ → Bool) → Prop)

local notation "G" => N.subdivide route
local notation "next" => subdividePrivatePrograms N route oldID newID portID prior
local notation "carry" => carryPred (Retains.site (Retains.subdivide N route)) pred

/-- Retained sites read exactly their original source-first incidence inputs.
Every new relay has one possible work word and reports no scalar. Its unique
passing condition compares both physical adjacent hops, including width zero. -/
theorem subdivide_tagModels (h : TagModels N oldID portID prior tags num pred) :
    TagModels G newID portID next (N.subdivideTables route tags) num carry := by
  rintro (v | j) z x
  · have original := h v (oldWires N route v z) (oldPorts N route v x)
    have words := read_inputs N route v oldID newID portID z x
    let p := prior v
    have wordEq := congrArg (fun a => p.retention.readInput (a ∘ Fin.cast p.size)) words
    have condition : (fun g : Fin p.birth.work → Bool => carry (.inl v) (extendWork g)) =
        fun g => pred v (extendWork g) := funext fun g =>
      propext (carryPred_old (Retains.subdivide N route).site pred v (extendWork g))
    rw [original_table N route v z x tags]
    change Nonempty (Site.TagRead p.birth
      (p.retention.readInput ((inputWords G newID portID (.inl v) z x ∘ read N route v oldID newID portID) ∘ Fin.cast p.size))
      (fun g => carry (.inl v) (extendWork g)) _ num)
    rw [wordEq,condition]
    exact original
  · let site := relaySite N route newID portID j
    let input := inputWords G newID portID (.inr j) z x
    let test := z (leftHop N route j) = z (rightHop N route j)
    let tag : Entry Param Gadget := if test then 1 else 0
    change Nonempty (Site.TagRead site input (fun g => carry (.inr j) (extendWork g)) tag num)
    refine ⟨⟨Fin.elim0,[],carryPred_new _ _ (fun u e => by change Sum.inl u = Sum.inr j at e; cases e) _,?_,?_⟩⟩
    · intro g os _
      have uniq : g = (Fin.elim0 : Fin 0 → Bool) := funext fun i => Fin.elim0 i
      rw [relay_observe N route newID portID j]
      change (if (relayRecord N route newID portID j).Valid [] (Inherited.bits g
        (inputWords G newID portID (.inr j) z x)) then some [] else none) = some os ↔ _
      have valid := relay_valid_inputs N route newID portID j z x g
      split
      · rename_i ok
        have pass : test := valid.mp ok
        simp [tag,pass,uniq,eq_comm]
        exact fun _ => rfl
      · rename_i bad
        have fail : ¬test := fun h => bad (valid.mpr h)
        simp [tag,fail]
    · intro _ label
      by_cases pass : test <;> simp only [tag,pass,ite_true,ite_false,List.filterMap_nil,List.count_nil] <;> rfl

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveExteriorPin
section
/-! # Moving the single native substituted-index guess outside the exterior route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator CompactMachine
open CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (ib hb sb : Fin (R+1) → ℕ)
variable {axes b h K sym : ℕ} {id : TableEntry axes b h K sym → ℕ} {gen : Fragment IO}

/-- Interpret the same bits on a real positive team whose startup measured the
specified physical pin bank. The cast changes only the dependent index proof. -/
def teamGuessEquiv (u : Fin (R+1)) (T : PositiveTeam id gen n w)
    (width : T.guessWidth = (G.pinLayout u (ib u) (hb u) (sb u)).guessWidth) :
    TeamGuess G ib hb sb u ≃ (Fin T.guessWidth → Bool) :=
  Equiv.arrowCongr (finCongr width.symm) (Equiv.refl Bool)

/-- Native positive team preparations on all real pin guesses. The only free
guess among the teams is the one true raw substituted-index word at team zero. -/
noncomputable def positiveJointPrefixes (T : Fin (R+1) → PositiveTeam id gen n w)
    (width : ∀ u, (T u).guessWidth = (G.pinLayout u (ib u) (hb u) (sb u)).guessWidth) :
    let pin := fun (bits : Fin d → Bool) u => teamGuessEquiv G ib hb sb u (T u) (width u) ((G.jointGuess ib hb sb).symm bits u)
    (∀ u : Fin (R+1), (T u).Prefix) ≃
      Σ bits : Fin d → Bool, ∀ u, SignedPreps id (T u).pub (T u).routines gen n (T u).bank (T u).memory (T u).pins (pin bits u) := by
  intro pin
  let prep (u : Fin (R+1)) := SignedPreps id (T u).pub (T u).routines gen n (T u).bank (T u).memory (T u).pins
  let cast (u : Fin (R+1)) := teamGuessEquiv G ib hb sb u (T u) (width u)
  let adapted := Equiv.piCongrRight fun u => (Equiv.sigmaCongrLeft (β:=prep u) (cast u)).symm
  exact adapted.trans (G.jointPrefixes ib hb sb (fun u bits => prep u (cast u bits)))

variable {X : Type} (T : X → Fin (R+1) → PositiveTeam id gen n w)
    (width : ∀ x u, (T x u).guessWidth = (G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)

/-- An exterior may alter every team's actual boot bank, pin return and
prepared memory. Its physical index width is fixed, so the independent raw pin
can nevertheless be chosen before that exterior, with no loss of paths. -/
noncomputable def exteriorPinPrefixes :
    let pin := fun (x : X) (bits : Fin d → Bool) u => teamGuessEquiv G ib hb sb u (T x u) (width x u)
      ((G.jointGuess ib hb sb).symm bits u)
    (Σ x : X, ∀ u, (T x u).Prefix) ≃
      Σ bits : Fin d → Bool, (x : X) × ∀ u, SignedPreps id (T x u).pub (T x u).routines gen n
        (T x u).bank (T x u).memory (T x u).pins (pin x bits u) := by
  intro pin
  let prepare x bits := ∀ u, SignedPreps id (T x u).pub (T x u).routines gen n
    (T x u).bank (T x u).memory (T x u).pins (pin x bits u)
  let swap : (Σ x : X, Σ bits : Fin d → Bool, prepare x bits) ≃ (Σ bits : Fin d → Bool, Σ x : X, prepare x bits) :=
    { toFun := fun ⟨x,bits,q⟩ => ⟨bits,x,q⟩
      invFun := fun ⟨bits,x,q⟩ => ⟨x,bits,q⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.sigmaCongrRight fun x => positiveJointPrefixes G ib hb sb (T x) (width x)).trans swap

/-- The original accepting cell, tally and private-bit fibers may be carried
unchanged through the pin/exterior reindexing by evaluating them on the recovered
original preparations. -/
noncomputable def exteriorPinAssignments (fiber : (x : X) → ((u : Fin (R+1)) → (T x u).Prefix) → Type*) :
    let E := exteriorPinPrefixes G ib hb sb T width
    (Σ x : X, (p : (u : Fin (R+1)) → (T x u).Prefix) × fiber x p) ≃
      Σ z, fiber (E.symm z).1 (E.symm z).2 := by
  intro E
  exact (Equiv.sigmaAssoc fiber).symm.trans (Equiv.sigmaCongrLeft' E)

/-- The literal passing private-cell and subtotal witnesses are retained under
the actual pin/exterior permutation. The codomain's first coordinate is the one
raw substituted pin and its exterior is the original complete shared assignment. -/
noncomputable def acceptedExteriorPinEquiv (joined : ∀ x (p : (u : Fin (R+1)) → (T x u).Prefix),
    JoinedCells (fun u => (T x u).pub) (fun u => (T x u).postMemory) (fun u => (T x u).generated) p) :
    let E := exteriorPinPrefixes G ib hb sb T width
    ProcessorSlots.AcceptedExterior T joined ≃ Σ z, let original := E.symm z
      {a : (joined original.1 original.2).Private // positivePass (T original.1) (joined original.1) ⟨original.2,a⟩} := by
  intro E
  let fiber (x : X) (p : (u : Fin (R+1)) → (T x u).Prefix) :=
    {a : (joined x p).Private // positivePass (T x) (joined x) ⟨p,a⟩}
  let grouped : ProcessorSlots.AcceptedExterior T joined ≃ Σ x : X, (p : (u : Fin (R+1)) → (T x u).Prefix) × fiber x p :=
    { toFun := fun z => ⟨z.1,z.2.val.1,⟨z.2.val.2,z.2.property⟩⟩
      invFun := fun z => ⟨z.1,⟨⟨z.2.1,z.2.2.val⟩,z.2.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact grouped.trans (exteriorPinAssignments G ib hb sb T width fiber)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExteriorPrefixBanks
section
/-! # Reordering the actual exterior, joint preparations, cell banks and subtotal guesses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open TeamContraction TeamContraction.ProcessorSlots CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist Claim : Type} {Route : Hist → Type} {Bank : Hist → Type}
    {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (J : ∀ x (p : (u : Fin (R+1)) → (S x u).Prefix),
      JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)

/-- A prefix ends before any local cell validator or subtotal check.
It includes the real exterior and all teams' pin, geometry and route returns. -/
abbrev JointBeforeCells := (x : X) × ((u : Fin (R+1)) → (S x u).Prefix)

/-- The substituted raw pin, public history, routed cube payload, subtotal
header and arbitrarily proposed local report digits of the prefix. -/
abbrev PreparedFields (Raw Hist Claim : Type) (Route : Hist → Type)
    (Report : (i : Raw) → (q : Hist) → Route q → Type) :=
  (i : Raw) × (q : Hist) × (v : Route q) × Claim × Report i q v

variable (prep : JointBeforeCells S ≃ PreparedFields Raw Hist Claim Route Report)
    (banks : ∀ f : PreparedFields Raw Hist Claim Route Report,
      (J (prep.symm f).1 (prep.symm f).2).Private ≃ Bank f.2.1)

/-- The original unfiltered native assignment on the physical wire and RAM
states corresponding to these transmitted fields and this guessed private bank. -/
noncomputable def sourceCandidate (i : Raw) (q : Hist) (v : Route q × Bank q) (r : Report i q v.1) (c : Claim) :
    let p := prep.symm ⟨i,q,v.1,c,r⟩
    PositiveAssignment (S p.1) (J p.1) :=
  ⟨(prep.symm ⟨i,q,v.1,c,r⟩).2,(banks ⟨i,q,v.1,c,r⟩).symm v.2⟩

/-- The return predicate on that same unaltered native assignment. -/
def sourcePass (i : Raw) (q : Hist) (v : Route q × Bank q) (r : Report i q v.1) (c : Claim) : Prop :=
  let p := prep.symm ⟨i,q,v.1,c,r⟩
  positivePass (S p.1) (J p.1) (sourceCandidate S J prep banks i q v r c)

/-- First decode the prefix alone, then move the local private vectors next
to their payloads. The report and claim fields stay free until the actual
positive predicate on their original native prefix has been applied. -/
noncomputable def acceptedPrefixBankEquiv :
    AcceptedExterior S J ≃
      ((i : Raw) × (q : Hist) × (v : Route q × Bank q) × (r : Report i q v.1) ×
        {c : Claim // sourcePass S J prep banks i q v r c}) := by
  let B := fun z : JointBeforeCells S => (J z.1 z.2).Private
  let whole : (Σ z : JointBeforeCells S, B z) ≃ Σ f : PreparedFields Raw Hist Claim Route Report, Bank f.2.1 :=
    (Equiv.sigmaCongrLeft' (β:=B) prep).trans (Equiv.sigmaCongrRight banks)
  let test (f : Σ f : PreparedFields Raw Hist Claim Route Report, Bank f.2.1) :=
    sourcePass S J prep banks f.1.1 f.1.2.1 (f.1.2.2.1,f.2) f.1.2.2.2.2 f.1.2.2.2.1
  let collect : AcceptedExterior S J ≃ {z : Σ z : JointBeforeCells S, B z // test (whole z)} :=
    { toFun a := by
        let z : Σ z : JointBeforeCells S, B z := ⟨⟨a.1,a.2.val.1⟩,a.2.val.2⟩
        refine ⟨z,?_⟩
        have eq := whole.symm_apply_apply z
        have same : positivePass (S (whole.symm (whole z)).1.1) (J (whole.symm (whole z)).1.1)
            ⟨(whole.symm (whole z)).1.2,(whole.symm (whole z)).2⟩ := by rw [eq]; exact a.2.property
        exact same
      invFun z := by
        refine ⟨z.val.1.1,⟨⟨z.val.1.2,z.val.2⟩,?_⟩⟩
        have same : positivePass (S (whole.symm (whole z.val)).1.1) (J (whole.symm (whole z.val)).1.1)
            ⟨(whole.symm (whole z.val)).1.2,(whole.symm (whole z.val)).2⟩ := z.property
        exact whole.symm_apply_apply z.val ▸ same
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let spell : {f // test f} ≃ ((i : Raw) × (q : Hist) × (v : Route q × Bank q) ×
      (r : Report i q v.1) × {c : Claim // sourcePass S J prep banks i q v r c}) :=
    { toFun a := ⟨a.val.1.1,a.val.1.2.1,(a.val.1.2.2.1,a.val.2),a.val.1.2.2.2.2,a.val.1.2.2.2.1,a.property⟩
      invFun a := ⟨⟨⟨a.1,a.2.1,a.2.2.1.1,a.2.2.2.2.val,a.2.2.2.1⟩,a.2.2.1.2⟩,a.2.2.2.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (collect.trans (Equiv.subtypeEquivOfSubtype (p:=test) whole)).trans spell

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalPinStart
section
/-! # Physical post-boot pin states on every positive exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator BorderVNP.Cube

/-- The booted hardware and its actual pin substitution. These data precede
authentication of other teams' messages and therefore exist even on shared
exteriors that cannot complete their joint route. -/
structure PinStart (gen : Fragment IO) (n w : ℕ) where
  /-- Public argument words from the team’s processor header. -/
  pub : Arg → Word w
  /-- The routine table in which `install` places the cell generator. -/
  routines : TeamOpcode.Macros w 8
  /-- Post-boot register bank at entry to pin preparation. -/
  bank : Bank w
  /-- Post-boot memory at entry to pin preparation. -/
  memory : Memory w
  /-- Number of independent bits substituted at the team’s pins. -/
  guessWidth : ℕ
  /-- Bijection between pin bit vectors and native pin-preparation returns from this state. -/
  pins : (Fin guessWidth → Bool) ≃ Pins.Return pub (install gen n routines) bank memory

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}

/-- Forget the post-route certificates while retaining the genuine pin
banks and every preparation opcode. -/
def PositiveTeam.start (T : PositiveTeam id gen n w) : PinStart gen n w :=
  ⟨T.pub,T.routines,T.bank,T.memory,T.guessWidth,T.pins⟩

/-- An initially unchecked returning pre-call path. -/
abbrev PinStart.Prefix (T : PinStart gen n w) (id : TableEntry axes b h K s → ℕ) :=
  Σ x : Fin T.guessWidth → Bool, SignedPreps id T.pub T.routines gen n T.bank T.memory T.pins x

/-- Every team can reach its private call boundary on the same exterior.
This asks nothing about its eventual private checks or its residue value. -/
def PinStart.jointSupport (id : TableEntry axes b h K s → ℕ) (T : Fin (R+1) → PinStart gen n w) : Prop :=
  ∀ u, Nonempty ((T u).Prefix id)

/-- The full tuple of returning preparations already certifies joint support.
Thus restricting the stronger local post-route certificates to supported exteriors
retains every genuine pre-call path. -/
noncomputable def PinStart.supportedPrefixes {X : Type} (U : X → Fin (R+1) → PinStart gen n w)
    (S : {x : X // jointSupport id (U x)} → Fin (R+1) → PositiveTeam id gen n w)
    (same : ∀ x u, (S x u).start=U x.val u) :
    JointBeforeCells S ≃ ((x : X) × ((u : Fin (R+1)) → (U x u).Prefix id)) := by
  let transfer (x : {x : X // jointSupport id (U x)}) :=
    Equiv.piCongrRight (fun u => Equiv.cast (congrArg (fun z : PinStart gen n w => z.Prefix id) (same x u)))
  let forget : ((x : {x : X // jointSupport id (U x)}) × ((u : Fin (R+1)) → (U x.val u).Prefix id)) ≃
      ((x : X) × ((u : Fin (R+1)) → (U x u).Prefix id)) :=
    ⟨fun a => ⟨a.1.val,a.2⟩,fun a => ⟨⟨a.1,fun u => ⟨a.2 u⟩⟩,a.2⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Equiv.sigmaCongrRight transfer).trans forget

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedPrefixDomain
section
/-! # The public domain of jointly returning native preparations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped BigOperators Classical

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X : Type} {positive : X → Prop} (U : {x // positive x} → Fin (R+1) → PinStart gen n w)

/-- A shared exterior has pre-call support if it agrees at startup and every
team can finish its preparation on the physical banks supplied by that startup. -/
def preCallSupport (id : TableEntry axes b h K s → ℕ) (x : X) : Prop :=
  ∃ hx : positive x, jointSupport id (U ⟨x,hx⟩)

/-- Extract the local returning prefixes on the supported part of the
ordinary exterior type used to index the evaluated column. -/
theorem preCallSupport_iff (x : X) (hx : positive x) :
    preCallSupport U id x ↔ jointSupport id (U ⟨x,hx⟩) :=
  ⟨fun ⟨_,r⟩ => r,fun r => ⟨hx,r⟩⟩

/-- On a shared exterior that passes startup and lacks joint support, the
native product vanishes as soon as each missing prefix excludes an accepting
run on its team. This criterion includes all prefixes with zero reader value. -/
theorem product_zero_off_support (x : X) (hx : positive x) (bad : ¬ preCallSupport U id x)
    (value : Fin (R+1) → ℤ)
    (missing : ∀ u, ¬ Nonempty ((U ⟨x,hx⟩ u).Prefix id) → value u = 0) : ∏ u, value u = 0 := by
  classical
  have empty : ¬ ∀ u, Nonempty ((U ⟨x,hx⟩ u).Prefix id) :=
    fun all => bad ((preCallSupport_iff U x hx).2 all)
  obtain ⟨u,none⟩ := not_forall.mp empty
  exact Finset.prod_eq_zero (Finset.mem_univ u) (missing u none)

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTimedScaleModes
section
/-! # Broadcast-mode decomposition at the diagonal's actual resource scales -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

/-- At one true physical geometry, all installed packet and literal assignments
have the reference contribution and the charged evaluator contribution. The initial
RAM ticks, burst bound and private cutoff are the manuscript's actual rounded values. -/
def PacketModesAtScale {Q Γ : Type} [Fintype Q] {m g r n R w e : ℕ} {α ξ : ℝ}
    (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
    (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark)
      ((withStartup eval).slots+1) 64 32 α ξ r n R w e) : Prop :=
  let P := (withStartup eval).program
  let physical := TimedProcessor.machine P lib mark
  ∀ (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (advice : Fin (R+1) → Fin r → Bool)
    (free : Fin (R+1) → Fin r → Fin (freeWidth physical α 32 64 r w n) → Bool)
    {d : ℕ} (pack : Fin (R+1) → ReferencePacket w d) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool),
    let S := TimedProcessor.scaleData P lib mark geo pub reg advice free
    let G := wiringWith physical P (S.withPacket pack) d (link ξ (R+1) n) n e geo.fits
    (∀ u, (args u).Fitted G u (pack u) (pub u) (adviceOffsetWith physical r 32 64 w n)) →
    Diagonal.signedContraction G.slot pin =
      (if pin=(pack 0).reference then 1 else 0) +
      ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        pub reg args pin (ticks ξ r n) (width n (1/2)) (n^25) ext u

/-- Any calibrated geometry for this timed executable gives the packet identity,
using a threshold independent of its team counts, word width and sorter depth. -/
theorem eventually_modes_of_geometry {Q Γ : Type} [Fintype Q] {m g : ℕ} {ξ η : ℝ}
    (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ) (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ t : ℕ in atTop, ∀ (α : ℝ) (R r w e : ℕ), 0 < r → R+1 ≤ width (t+1) η →
    ∀ geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark)
      ((withStartup eval).slots+1) 64 32 α ξ r (t+1) R w e, PacketModesAtScale eval lib mark geo := by
  filter_upwards [eventually_sewn_packet_modes hξ small eta eval he lib mark distinct] with t modes
  intro α R r w e hr exterior geo pub reg advice free d pack args pin S G fitted
  have hH : block ξ (t+1) ≤ t+1 := by
    have localCap := geo.baseline.rowCapacity
    have fit := geo.baseline.localSort
    omega
  exact modes R r w _ d e S pack geo.fits hr geo.baseline geo.widened geo.dimensions
    geo.comparators hH exterior le_rfl args pin fitted (fun ext u j =>
      TimedProcessor.scaleInput (withStartup eval).program lib mark geo (S.withPacket pack) u j pin ext
        (args u).ibase (args u).hbase (args u).starbase)

/-- The common admissible exponent is chosen before the evaluator and the native
library. Every sufficiently large dimension simultaneously supports the actual timed
program, sorter and signed mode decomposition for all admitted team geometries. -/
theorem eventually_packetModesAtScale (D : ℕ) {α ξ η : ℝ}
    (hα : α < 3) (hξ : 0 < ξ) (small : ξ ≤ 1) (order : ξ ≤ α) (eta : η ≤ 1-ξ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ {Q Γ : Type} [Fintype Q] {m g : ℕ} (eval : Code),
      eval.withoutAccept = true → ∀ (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ),
      (∀ j, (lib j).alphabet.blank ≠ mark j) → ∀ᶠ t : ℕ in atTop, ∀ r : ℕ,
      0 < r → (r : ℝ) ≤ (2 : ℝ)^(((t+1 : ℕ) : ℝ)^ω) → ∀ R : ℕ, R+1 ≤ width (t+1) η →
      let P := (withStartup eval).program
      let w := logWidth r (t+1)^(D+1)
      let e := Wires.sortExponent (block ξ (t+1))
      ∃ geo : Scale (TimedProcessor.machine P lib mark) ((withStartup eval).slots+1) 64 32 α ξ r (t+1) R w e,
        PacketModesAtScale eval lib mark geo := by
  obtain ⟨ω,positive,scale⟩ := FieldProcessor.eventually_programGeometry D hα hξ (by linarith) order
  refine ⟨ω,positive,?_⟩
  intro Q Γ inst m g eval he lib mark distinct
  let P := (withStartup eval).program
  let physical := TimedProcessor.machine P lib mark
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (scale P lib physical),
    eventually_modes_of_geometry hξ small eta eval he lib mark distinct] with t geometry modes
  intro r hr admissible R exterior _ w e
  have geo := geometry r hr admissible R
  exact ⟨geo,modes α R r w e hr exterior geo⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTimedArena
section
/-! # Installed broadcast operands from the physical timed startup arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamSite TeamScales
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

/-- The addresses consumed by the unit branch and the common header reader in a
contiguous physical arena. The live and substituted index each have a full pin region. -/
def StartupArena.unitAddresses {w d : ℕ} (A : StartupArena) (off : ℕ) (p : ReferencePacket w d) : UnitAddresses :=
  ⟨A.header,A.broadcastBase,A.ibase,A.hbase,A.dense+p.offset,⟨off,A.copied,A.dense⟩⟩

/-- The physical input precedes all scratch regions. The literal length includes
the executable prefix of the actual timed machine and its whole free suffix. -/
noncomputable def programArena (physical : UniversalMachine.Program)
    (R r w n free link header copied : ℕ) : StartupArena :=
  ⟨R+1,r,entryLiteral physical (w+1) n (prefixCapacity r 32 64 w n+1+free),link,header,copied⟩

/-- The true allocated public word bank satisfies all eight readout conditions on
the actual wiring. This includes the advised reference offset and disjoint copies. -/
theorem fitted_programArena {pc routines R r w a d link n e : ℕ}
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n e)
    (header copied : ℕ) (u : Fin (R+1)) (p : ReferencePacket w d) (extra : Arg → Word w)
    (three : 2 < R+1) (hdr : 0 < header) (cap : header ≤ r*link)
    (length : p.bits.length ≤ copied) (copies : copied ≤ r) :
    let A := programArena physical R r w n a link header copied
    let off := adviceOffsetWith physical r 32 64 w n
    let B := A.operands u off p
    let G := wiringWith physical P S d link n e fit
    A.next < 2^w → (A.unitAddresses off p).Fitted G u p (B.bank extra) off := by
  intro A off B G ceiling
  have pos := hdr.trans_le cap
  have slot : off < A.literal := by
    dsimp [A,off,programArena,adviceOffsetWith,entryLiteral]
    omega
  have all := A.fits u off p three (Nat.pos_of_mul_pos_right pos) ((Nat.zero_le _).trans_lt slot)
    (Nat.pos_of_mul_pos_left pos) hdr (Nat.mul_comm r link ▸ cap) slot length copies ceiling
  have frame : ((B.bank extra) 0).val = A.frame := B.frameBase_word extra all.1
  constructor
  · exact B.packetFrame extra all.1
  · rw [frame]; exact all.2.1
  · rw [frame]; exact all.2.2.1
  · rw [frame]; exact all.2.2.2.1
  · rfl
  · exact length
  · rfl
  · left
    change A.dense+p.offset+d ≤ A.dense+copied
    rw [p.bits_length] at length
    omega

variable {Q Γ : Type} [Fintype Q] {m g r n R w e d : ℕ} {α ξ : ℝ}
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark)
  ((withStartup eval).slots+1) 64 32 α ξ r n R w e)

/-- The exact wired native decomposition on allocated scalar operands, for
arbitrary evaluator fields, private data literals, initial registers and live pins. -/
def AllocatedPacketModes (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d) : Prop :=
  let P := (withStartup eval).program
  let physical := TimedProcessor.machine P lib mark
  let free := freeWidth physical α 32 64 r w n
  let A := programArena physical R r w n free (link ξ (R+1) n) header copied
  let off := adviceOffsetWith physical r 32 64 w n
  let args := fun u => A.unitAddresses off (pack u)
  ∀ (extra : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (fields : Fin (R+1) → Fin r → Fin free → Bool) (pin : Fin d → Bool),
    let pub := fun u => (A.operands u off (pack u)).bank (extra u)
    let S := TimedProcessor.scaleData P lib mark geo pub reg (fun _ _ => false) fields
    let G := wiringWith physical P (S.withPacket pack) d (link ξ (R+1) n) n e geo.fits
    Diagonal.signedContraction G.slot pin =
      (if pin=(pack 0).reference then 1 else 0) +
      ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        pub reg args pin (ticks ξ r n) (width n (1/2)) (n^25) ext u

/-- Instantiate the true bank and disjoint addressed ranges on the timed scale. -/
theorem PacketModesAtScale.allocated (modes : PacketModesAtScale eval lib mark geo)
    (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d)
    (three : 2 < R+1) (hdr : 0 < header) (cap : header ≤ r*link ξ (R+1) n)
    (length : ∀ u, (pack u).bits.length ≤ copied) (copies : copied ≤ r) :
    let physical := TimedProcessor.machine (withStartup eval).program lib mark
    let free := freeWidth physical α 32 64 r w n
    let A := programArena physical R r w n free (link ξ (R+1) n) header copied
    A.next < 2^w → AllocatedPacketModes eval lib mark geo header copied pack := by
  intro physical free A ceiling extra reg fields pin pub S G
  let off := adviceOffsetWith physical r 32 64 w n
  let args := fun u => A.unitAddresses off (pack u)
  apply modes pub reg (fun _ _ => false) fields pack args pin
  intro u
  exact fitted_programArena physical (withStartup eval).program (S.withPacket pack) geo.fits
    header copied u (pack u) (extra u) three hdr cap (length u) copies ceiling

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTimedArenaReject
section
/-! # Rejection and local readiness on the allocated timed packet arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

set_option maxRecDepth 4000

variable {Q Γ : Type} [Fintype Q] {m g r n R w e d : ℕ} {α ξ : ℝ}
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
local notation "P" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine P lib mark
local notation "a" => freeWidth physical α 32 64 r w n
local notation "l" => link ξ (R+1) n
local notation "off" => adviceOffsetWith physical r 32 64 w n
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1) 64 32 α ξ r n R w e)
variable (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d)
local notation "arena" => programArena physical R r w n a l header copied
local notation "args" => fun u : Fin (R+1) => StartupArena.unitAddresses arena off (pack u)
local notation "encoded" => fun (extra : Fin (R+1) → Arg → Word w) u =>
  PacketOperands.bank (StartupArena.operands arena u off (pack u)) (extra u)

/-- The actual encoded operands and runtime allowance for every site on the same
chosen geometry. Both assertions apply before choosing a live pin or exterior. -/
def AllocatedPacketReady : Prop :=
  ∀ (S : SiteData R r 64 32 w a) (extra : Fin (R+1) → Arg → Word w) (u : Fin (R+1)),
    let G := wiringWith physical P (S.withPacket pack) d l n e geo.fits
    let addr := args u
    addr.Fitted G u (pack u) (encoded extra u) off ∧
      packetUnitBudget addr.advice.count w (G.transferFrame u addr.header addr.dst)
        (G.pinLayout u addr.ibase addr.hbase addr.starbase) ≤ ticks ξ r n

/-- A malformed assignment to the actual shared exterior contributes zero for
every external pin and every installed private literal, at the original tick cutoff. -/
def AllocatedPacketRejects : Prop :=
  ∀ (S : SiteData R r 64 32 w a) (extra : Fin (R+1) → Arg → Word w),
    S.publicWords = encoded extra → S.limit.val = ticks ξ r n → ∀ (pin : Fin d → Bool),
    let G := wiringWith physical P (S.withPacket pack) d l n e geo.fits
    ∀ ext, ¬ PositiveExterior G args pin w ext →
      (∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u) = 0

theorem AllocatedPacketReady.rejects (he : eval.withoutAccept = true)
    (ready : AllocatedPacketReady eval lib mark geo header copied pack) :
    AllocatedPacketRejects eval lib mark geo header copied pack := by
  intro S extra words ticksEq pin G
  apply positive_mask_reject physical eval (TeamSiteEvents.macros lib (n^25+1)) S pack geo.fits args pin he
  · intro u
    rw [words]
    exact (ready S extra u).1
  · intro u
    rw [ticksEq]
    exact (ready S extra u).2

/-- A single length threshold gives local readiness of every fitted packet arena.
The time estimate uses the full measured startup, broadcast and unit path. -/
theorem eventually_allocatedPacketReady {ξ η : ℝ} (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ {α : ℝ} {R r w e d : ℕ} (geo : Scale physical ((withStartup eval).slots+1)
      64 32 α ξ r n R w e) (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d),
      2 < R+1 → (R+1:ℕ) ≤ (n:ℝ)^η → 0 < header → header ≤ r*link ξ (R+1) n →
      (∀ u, (pack u).bits.length ≤ copied) → copied ≤ r →
      let free := freeWidth physical α 32 64 r w n
      let A := programArena physical R r w n free (link ξ (R+1) n) header copied
      A.next < 2^w → AllocatedPacketReady eval lib mark geo header copied pack := by
  filter_upwards [eventually_packetUnitBudget_le_ticks hξ small eta] with n budget
  intro α R r w e d geo header copied pack three teams hdr cap length copies free A ceiling S extra u G addr
  have h := fitted_programArena physical P (S.withPacket pack) geo.fits header copied u (pack u) (extra u)
    three hdr cap (length u) copies ceiling
  exact ⟨h,budget w d _ (pack u) addr.advice (G.transferFrame u addr.header addr.dst)
    (G.pinLayout u addr.ibase addr.hbase addr.starbase) h.physical rfl teams h.packet h.gather.count rfl⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalUnitClock
section
/-! # Site-independent length of the transmitted packet unit check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamScales TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

set_option maxRecDepth 4000

variable {Q Γ : Type} [Fintype Q] {m g r n R w e d : ℕ} {α ξ : ℝ}
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
local notation "P" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine P lib mark
local notation "a" => freeWidth physical α 32 64 r w n
local notation "l" => link ξ (R+1) n
local notation "off" => adviceOffsetWith physical r 32 64 w n
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1) 64 32 α ξ r n R w e)
variable (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d)
local notation "arena" => programArena physical R r w n a l header copied
local notation "args" => fun u : Fin (R+1) => StartupArena.unitAddresses arena off (pack u)
local notation "encoded" => fun (extra : Fin (R+1) → Arg → Word w) u =>
  PacketOperands.bank (StartupArena.operands arena u off (pack u)) (extra u)


/-- The physical unit check inspects all partner blocks, the common header
and every pin. Its cost is independent of any literal, numeric pin value,
or address of the stored reader program. -/
def lengthUnitBudget (teams processors ell hdr pins bits copied : ℕ) :=
  packetUnitBudget copied bits (⟨0,teams,processors,0,ell,hdr,0⟩ : BroadcastFrame)
    (⟨0,teams,processors,0,ell,pins,0,0,0⟩ : Layout)

/-- Extract the numerical budget from the actual readiness certificate on
the chosen geometry, reserving the same tick for every team and exterior. -/
theorem AllocatedPacketReady.lengthClock (ready : AllocatedPacketReady eval lib mark geo header copied pack) :
    lengthUnitBudget (R+1) r l header d w copied ≤ ticks ξ r n := by
  let S := TimedProcessor.scaleData P lib mark geo (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ => false) (fun _ _ _ => false)
  exact (ready S (fun _ _ => 0) 0).2

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewEnrichedSum
section
/-! # Exterior sewing on the histories returned by the enriched site machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)
    {Team Param Gadget Hidden : Type} [Fintype Team] [Fintype Param] [Fintype Hidden] {exp : ℕ}
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- Enumerate the nested original team owners of the tagged terminal. -/
noncomputable local instance {j : ℕ} : Fintype (Port (fan S) Team j) := Replay.batchFinite (fan S) Team j

/-- The actual tagged terminal after pairing the partner-field intervals at
their retained hosts and grouping the free literal and pin fields. -/
noncomputable def enrichedSewnTerm (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden) :=
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  h.grouped hg (GridHosts.gridRoom G Fintype.card_pos)
    (FineView.tracked L lane (EnrichedOuterReplay.terminal M y hy pos bottom base q z).flat)

omit [Fintype Hidden] in
/-- The partner-wire intervals and grouped free words feed the original
local table at the same retained vertex. Its scalar occurrences therefore
use the payload already charged to that vertex before sewing. -/
theorem enrichedSewn_payloadBound (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden)
    (payload : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site → ℕ)
    (bound : PayloadBound (EnrichedOuterReplay.terminal M y hy pos bottom base q z).flat.tags payload) :
    PayloadBound (enrichedSewnTerm G axes gridDepth order position count M bottom installed
      y hy pos base hg q z).tags payload := by
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  have preserve (tag : Tracked (Port (fan S) Team T) Param Gadget exp L)
      (ht : PayloadBound tag.tags payload) :
      PayloadBound (h.grouped hg (GridHosts.gridRoom G Fintype.card_pos) (FineView.tracked L lane tag)).tags payload :=
    fun v _ _ g => ht v _ _ g
  exact preserve _ bound

/-- Literal, pin and shared wire bits at the actual original grid lanes. -/
noncomputable def enrichedGridInputs (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :=
  FineView.extend (GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos
    ((fan S)^T) copies count) (fun p _ => Prewire.publicBits G p.1 pin ext p.2)

/-- An original processor sees its own ordered public bits at its copy's
actual lane in the bottom grouped word. -/
theorem enrichedGridInputs_read (pin : Fin pins → Bool) (ext : Exterior R r link → Bool)
    (i : Fin ((fan S)^T)) (c : Fin copies) (v : Fin r × Fin (Prewire.publicWidth G)) :
    let N := GridHosts.tileCount axes gridDepth
    let g := GridHosts.inputBlockWidth r n axes gridDepth
    let lane := Network.repeatLane (fun _ : Fin N => g) (GridHosts.wiredLane G N Fintype.card_pos) copies (c,v)
    enrichedGridInputs G axes gridDepth count pin ext (i,lane.1) lane.2 =
      Prewire.publicBits G ((GridHosts.teamBlocks ((fan S)^T) copies count).symm (i,c)) pin ext v :=
  GridHosts.grouped_publicBits G Fintype.card_pos ((fan S)^T) copies count pin ext i c v

set_option maxHeartbeats 2000000 in
/-- Summing the post-sew terms of the complete enriched program computes
the common exterior-wire sum, retaining its actual public branch enumeration
and independent private choices on all original copies. -/
theorem sum_enriched_sewn (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (∑ ext : Exterior R r link → Bool, ∏ i : Fin ((fan S)^T), ∑ z : Hidden,
      ((base z).valued values).tensor (fun p => enrichedGridInputs G axes gridDepth count pin ext (i,p))) =
      ∑ q : (packHistory bottom M.epoch T).Index, ∑ z : Fin ((fan S)^T) → Hidden,
        ((enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hg q z).valued values).tensor bank := by
  let H := packHistory bottom M.epoch T
  let input := enrichedGridInputs G axes gridDepth count pin
  let tag := EnrichedOuterReplay.terminal M y hy pos bottom base
  let term (q : H.Index) (z : Fin ((fan S)^T) → Hidden) (ext : Exterior R r link → Bool) :=
    ((tag q z).flat.valued values).tensor (input ext)
  calc
    _ = ∑ ext, ∑ q : H.Index, ∑ z, term q z ext :=
      Finset.sum_congr rfl fun ext _ => EnrichedOuterReplay.terminal_sum M y hy pos bottom base values lookup (input ext)
    _ = ∑ q : H.Index, ∑ z, ∑ ext, term q z ext := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro z _
      let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
      let L := (flattenPack T (H.term q).val.pack).layout
      exact (physical_grouped G h hg (GridHosts.gridRoom G Fintype.card_pos)
        (FineView.tracked L _ (tag q z).flat) values pin bank delivered).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end
