-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0037
import OAI.Computability.BorderVNP.TeamSiteTimedDispatch
import OAI.Fused.B0369x1
import OAI.Fused.B0301x2
import OAI.Fused.W0038
import OAI.Fused.B0390x0
import OAI.Computability.BorderVNP.PackedInheritedWorkDirectory
import OAI.Fused.W0034b
import OAI.Fused.B0300x0
import OAI.Fused.W0016
import OAI.Fused.W0039
import OAI.Fused.W0015
import OAI.Fused.B0327x1
import OAI.Fused.B0279x8
import OAI.Fused.B0355x0
import OAI.Fused.B0321x1

-- SOURCE OAI.Computability.BorderVNP.TeamSiteTimedScaleData
section
/-! # The manuscript's literal, exterior and native rows for the timed signed processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM UniversalMachine TeamContraction TeamContraction.ProcessorSlots TeamScales
open TeamSiteConsistency TeamSiteEvents
open FieldProcessor (Scale freeWidth)
open scoped BigOperators Classical

variable {pc reg args routines m g teams other n w e : ℕ} {Q Γ : Type} [Fintype Q] {α ξ : ℝ}
variable (P : TeamOpcode.Program pc reg args routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
variable (geo : Scale (machine P lib mark) pc reg args α ξ teams n other w e)

/-- The actual parser header pins the logical block, burst and team cutoff to their
paper values. Its free portion follows the real trusted-clock executable prefix. -/
noncomputable def scaleData (pub : Fin (other+1) → Fin args → Word w) (regs : Fin (other+1) → Fin reg → Word w)
    (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib mark) α args reg teams w n) → Bool) :
    SiteData other teams reg args w (freeWidth (machine P lib mark) α args reg teams w n) :=
  ⟨pub,⟨block ξ n,geo.baseline.blockWord⟩,⟨ticks ξ teams n,geo.baseline.tickWord⟩,
    ⟨width n (1/2),geo.baseline.capWord⟩,regs,advice,free⟩

/-- Every processor reads two full literal fields and one directed exterior field for
each other team. The size bound is independent of their chosen bits. -/
theorem scaleInput (S : SiteData other teams reg args w (freeWidth (machine P lib mark) α args reg teams w n))
    {d : ℕ} (u : Fin (other+1)) (j : Fin teams) (pin : Fin d → Bool)
    (ext : Exterior other teams (link ξ (other+1) n) → Bool) (ib hb sb : ℕ) :
    let G := wiringWith (machine P lib mark) P S d (link ξ (other+1) n) n e geo.fits
    ((G.processorFields u pin ext ib hb sb).row j).length ≤ 3*block ξ n := by
  intro G
  apply ((G.processorFields u pin ext ib hb sb).row_length j).trans_le
  let lit := entryLiteral (machine P lib mark) (w+1) n (prefixCapacity teams args reg w n+1+freeWidth (machine P lib mark) α args reg teams w n)
  change lit + ((other+1)-1)*link ξ (other+1) n + lit ≤ 3*block ξ n
  have hl : lit = literal α n := geo.literalSize
  rw [Nat.add_sub_cancel,hl]
  exact (show literal α n+other*link ξ (other+1) n+literal α n = 2*literal α n+other*link ξ (other+1) n by omega) ▸ geo.localInput

/-- One native signed execution value per team uses the true initial row bits,
the original private instruction tables with the exact `n^25` cutoff, and its
actual finite-PC start. -/
noncomputable def scaleMachine (pub : Fin args → Word w) (regs : Fin reg → Word w) (rows : Fin teams → List Bool) :
    MachineInput w (TeamOpcode.State w pc reg) :=
  ⟨P.fetch pub (macros lib (n^25+1)),⟨P.base.entry,regs⟩,(List.ofFn rows).flatten.length,
    TeamTapeInputEmit.headerWord w (List.ofFn rows).flatten⟩

/-- Exact signed contraction on the real trusted processor at a fixed admissible scale,
for every external pin and all independent data literal choices. -/
def AtScale : Prop :=
  ∀ (pub : Fin (other+1) → Fin args → Word w) (regs : Fin (other+1) → Fin reg → Word w)
    (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib mark) α args reg teams w n) → Bool)
    {d : ℕ} (pin : Fin d → Bool) (ib hb sb : Fin (other+1) → ℕ),
    let S := scaleData P lib mark geo pub regs advice free
    let G := wiringWith (machine P lib mark) P S d (link ξ (other+1) n) n e geo.fits
    Diagonal.signedContraction G.slot pin =
      ∑ ext, ∏ u, let rows := (G.processorFields u pin ext (ib u) (hb u) (sb u)).row
        nativeValue (scaleMachine (n := n) P lib (pub u) (regs u) rows) (ticks ξ teams n) (width n (1/2)) (n^25)

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryFinalDirectory
section
/-! # Identifying a sorted sparse cell with its actual network directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open Crossing Shortening CellSparse CellSparse.Packet Packing Packing.Inherited RoutingISA.CellPacket

variable {s C : ℕ} {Orig A : Type}

/-- The actual per-cell task constructed from its numeric source ranges,
externals, one-copy tables, and the site-major geometry output. -/
def Directory.placed (G : Directory (Fin s) Orig C) (c : Fin C) (H : ℕ) (slot : Orig → ℕ)
    (fs : Orig → List Factor) (pub desc ext scratch burst : ℕ) (external : List Bool) : Placed Orig :=
  ⟨G.privateWires c,G.cellBoxes c,G.cellRecords c,G.reports c,slot,H,fs,pub,desc,ext,scratch,burst,external⟩

private theorem actual_table (owner : Fin s → Fin C) (c : Fin C) (xs ys : Fin s → List A)
    (cells : ∀ i, owner i = c → xs i = ys i) :
    (owned c owner (List.finRange s)).flatMap xs = BankBoxOrdinal.table (fun i => (owner i).val) ys c.val := by
  rw [BankBoxOrdinal.table_eq_filtered]
  simp only [Fin.val_inj]
  apply List.flatMap_congr
  intro i hi
  exact cells i (of_decide_eq_true (List.mem_filter.mp hi).2)

variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
variable (state : N.Site → Site)

/-- Per-slot identification of the actually emitted tables and anchored record blocks
identifies the entire public/opaque cell directory. Empty geometry slots outside
this cell (in particular the inactive sentinel) impose no constraint. -/
theorem Directory.placed_final (G : Directory (Fin s) Orig C) (c : Fin C) (H : ℕ) (slot : Orig → ℕ)
    (fs : Orig → List Factor) (pub desc ext scratch burst : ℕ) (external : List Bool)
    (ordered : G.sites=List.finRange s)
    (tables : ∀ i, G.owner i=c → (G.boxes i).map (Source.factors fs) =
      FinalCell.slots siteID (fun v => (state v).boxes) i)
    (records : ∀ i, G.owner i=c → G.rows i = FinalCell.slots siteID
      (fun v => (state v).placedRows (CellAddresses.siteBase N cell (cell v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
        (FinalCell.firstBox siteID (fun z => (G.owner z).val) state v) ++
        FinalCell.binding N cell siteID edgeID portID state v) i) :
    (G.placed c H slot fs pub desc ext scratch burst external).directory =
      FinalCell.directory (fun z => (G.owner z).val) N cell siteID edgeID portID state c.val (G.reports c) := by
  let target := FinalCell.directory (fun z => (G.owner z).val) N cell siteID edgeID portID state c.val (G.reports c)
  have bx : (G.cellBoxes c).map (Source.factors fs) = target.boxes := by
    rw [FinalCell.directory_boxes]
    simp only [Directory.cellBoxes,ordered,List.map_flatMap]
    exact actual_table G.owner c _ _ tables
  have rr : G.cellRecords c = target.records := by
    rw [FinalCell.directory_rows]
    simp only [Directory.cellRecords,ordered]
    exact actual_table G.owner c _ _ records
  change CellSparse.Directory.mk ((G.cellBoxes c).map (Source.factors fs)) (G.cellRecords c) (G.reports c) = target
  rw [bx,rr]
  rfl

end CellPacketGeometry.SiteWords

namespace RoutingISA.CellPacket.Supplement

open CellSparse
variable {Orig : Type}

/-- The actual supplemental call transports directly to the identified physical
network directory, preserving its private bank, external bits, and tail order. -/
theorem final_payload (p : Placed Orig) (D : Directory) (base : ℕ) (l : Layout) (extra : List Record)
    (physical : p.directory=D) :
    (task l p base extra).payload = Packet.input {D with records := D.records++extra} p.privateWires p.external := by
  have rr : p.rows = D.records := congrArg Directory.records physical
  rw [payload_eq,physical,rr]

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryOriginalSlots
section
/-! # Injecting each per-cell original site occurrence into the global source directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse Packet
variable {s C : ℕ} {Orig : Type}

/-- Original entries in global stable site and local box order, retaining the
physical final-cell label of each entry. Public paid boxes contribute no entry. -/
def Directory.originalRows (D : Directory (Fin s) Orig C) : List (Fin C × Orig) :=
  D.sites.flatMap fun i => ((D.boxes i).filterMap Sum.getRight?).map (Prod.mk (D.owner i))

/-- Stable input ordinals of the private entries read by the indicated cell. -/
def Directory.originalOrdinals (D : Directory (Fin s) Orig C) (c : Fin C) :
    List (Fin D.originalRows.length) :=
  (List.finRange D.originalRows.length).filter fun j => decide (D.originalRows[j.val].1 = c)

private theorem filter_map {U V : Type} (p : U → Bool) (f : U → V) (xs : List U) :
    (xs.filter p).map f = xs.filterMap (fun x => if p x then some (f x) else none) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

/-- Selecting the real original ordinals recovers the opaque part of the
actual per-cell box table. This includes sites at arbitrary positions in a
mixed public/private geometry roster. -/
theorem Directory.original_select (D : Directory (Fin s) Orig C) (c : Fin C) :
    (D.originalOrdinals c).map (fun j => D.originalRows[j.val].2) =
      (D.cellBoxes c).filterMap Sum.getRight? := by
  let r := D.originalRows
  let extract (ls : List (Fin C × Orig)) := ls.filterMap fun z => if z.1=c then some z.2 else none
  have canon : (D.originalOrdinals c).map (fun j => r[j.val].2) = extract r := by
    have eqn := congrArg extract (List.map_get_finRange r)
    simp only [extract,List.filterMap_map,Function.comp_def,List.get_eq_getElem] at eqn
    change ((List.finRange r.length).filter (fun i => decide (r[i.val].1=c))).map (fun j => r[j.val].2) =
      r.filterMap (fun z => if z.1=c then some z.2 else none)
    simpa only [filter_map,decide_eq_true_eq] using eqn
  rw [canon]
  unfold r Directory.originalRows Directory.cellBoxes
  generalize D.sites=xs
  induction xs with
  | nil => simp [extract,owned]
  | cons i xs ih =>
    by_cases live : D.owner i=c <;> simp [extract,owned,live,List.filterMap_map] at ih ⊢ <;> exact ih

/-- The actual globally stable ordinal of the cell-local opaque box occurrence. -/
def Directory.originalIndex (D : Directory (Fin s) Orig C)
    (z : Σ c : Fin C, Fin ((D.cellBoxes c).filterMap Sum.getRight?).length) : Fin D.originalRows.length :=
  let len : ((D.cellBoxes z.1).filterMap Sum.getRight?).length = (D.originalOrdinals z.1).length := by
    simpa only [List.length_map] using (congrArg List.length (D.original_select z.1)).symm
  (D.originalOrdinals z.1).get (z.2.cast len)

/-- A physically selected original source has both the requested cell owner
and the exact named one-copy box delivered by the private packet ABI. -/
theorem Directory.originalIndex_get (D : Directory (Fin s) Orig C)
    (z : Σ c : Fin C, Fin ((D.cellBoxes c).filterMap Sum.getRight?).length) :
    D.originalRows[(D.originalIndex z).val] = (z.1,((D.cellBoxes z.1).filterMap Sum.getRight?).get z.2) := by
  have mem : D.originalIndex z ∈ D.originalOrdinals z.1 := List.get_mem ..
  have own := of_decide_eq_true (List.mem_filter.mp mem).2
  have sz : z.2.val < (D.originalOrdinals z.1).length := by
    have eqn := congrArg List.length (D.original_select z.1)
    simp only [List.length_map] at eqn
    omega
  have hit := List.getElem_of_eq (D.original_select z.1) (by simpa using sz)
  simp only [List.getElem_map] at hit
  exact Prod.ext own hit

/-- All actual cell-local original entries inject into the flat private roster,
without any assumption of distinct numerical payloads or opaque source words. -/
def Directory.originalEmbedding (D : Directory (Fin s) Orig C) :
    (Σ c : Fin C, Fin ((D.cellBoxes c).filterMap Sum.getRight?).length) ↪ Fin D.originalRows.length where
  toFun := D.originalIndex
  inj' := by
    rintro ⟨c,i⟩ ⟨d,j⟩ eqn
    have a := D.originalIndex_get ⟨c,i⟩
    have b := D.originalIndex_get ⟨d,j⟩
    have cd : c=d := congrArg Prod.fst (a.symm.trans ((congrArg D.originalRows.get eqn).trans b))
    subst d
    have dup : (D.originalOrdinals c).Nodup := (List.nodup_finRange _).filter _
    have equal := dup.get_inj_iff.mp eqn
    have ij : i=j := Fin.ext (congrArg (fun t : Fin (D.originalOrdinals c).length => t.val) equal)
    subst j
    rfl

/-- Named entry injection into the *actual* input type, when the transmitted
original name roster is a permutation of the physical flat entry indices. -/
def Directory.deliveryEmbedding {entries : ℕ} (D : Directory (Fin s) (Fin entries) C)
    (once : (D.originalRows.map Prod.snd).Nodup) :
    (Σ c : Fin C, Fin ((D.cellBoxes c).filterMap Sum.getRight?).length) ↪ Fin entries where
  toFun z := D.originalRows[(D.originalIndex z).val].2
  inj' := by
    intro a b same
    apply D.originalEmbedding.injective
    let eqn := List.length_map (f := Prod.snd) (as := D.originalRows)
    let i := (D.originalIndex a).cast eqn.symm
    let j := (D.originalIndex b).cast eqn.symm
    have ij : (D.originalRows.map Prod.snd).get i = (D.originalRows.map Prod.snd).get j := by
      simpa [i,j,List.get_eq_getElem] using same
    exact Fin.ext (congrArg (fun t : Fin (D.originalRows.map Prod.snd).length => t.val) (once.get_inj_iff.mp ij))

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryOriginalRoster
section
/-! # One original opaque source entry at each genuine retained site host -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape SiteWords LiveWords

variable {a C cap d t entries : ℕ} {R B U V E : Type}

/-- An original site receives its immutable one-copy description. All other
anchors contain only public one-copy factor tables in their prescribed order. -/
noncomputable def originalBoxes (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor))
    (i : Fin a) : List (Source.Box (Fin entries)) :=
  (Function.partialInv entry i).elim ((known i).map Sum.inl) fun j => [.inr j]

/-- Exactly the host in the original transmission schedule has this opaque box. -/
theorem originalBoxes_at (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor)) (j : Fin entries) :
    originalBoxes entry known (entry j) = [.inr j] := by simp [originalBoxes,Function.partialInv_left entry.injective]

/-- Erasing public one-copy factors leaves precisely the inverse host lookup. -/
theorem originalBoxes_private (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor)) (i : Fin a) :
    (originalBoxes entry known i).filterMap Sum.getRight? = (Function.partialInv entry i).toList := by
  cases h : Function.partialInv entry i <;> simp [originalBoxes,h,List.filterMap_map]

variable (S : Schema R B) (L : Schema U V) (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 "G₀" => directory S L (originalBoxes entry known) sh lh priv rep args x y cells off box

/-- The full selected box roster in the actual final geometry contains precisely
the original transmission IDs in increasing host order. No birth, retention,
subdivision or final-binding row slot carries an additional private box. -/
theorem original_roster :
    (G₀).originalRows.map Prod.snd = (List.finRange a).filterMap (Function.partialInv entry) := by
  let G := G₀
  let keys (z : Slot a R U) := z.elim (fun i => (Function.partialInv entry i).toList) (fun _ => [])
  have each (i : Fin (roster a S L).length) :
      (((G.boxes i).filterMap Sum.getRight?).map (Prod.mk (G.owner i))).map Prod.snd =
        keys ((roster a S L).get i) := by
    change (((((roster a S L).get i).elim (originalBoxes entry known) (fun _ => [])).filterMap Sum.getRight?).map (Prod.mk (G.owner i))).map Prod.snd = _
    cases h : (roster a S L).get i <;> simp [keys,originalBoxes_private,List.map_map,Function.comp_def]
  change (G.originalRows.map Prod.snd) = _
  rw [Directory.originalRows,List.map_flatMap]
  change (List.finRange (roster a S L).length).flatMap _ = _
  refine (List.flatMap_congr (fun i _ => each i)).trans ?_
  have eqn := congrArg (List.flatMap keys) (List.map_get_finRange (roster a S L))
  simp only [List.flatMap_map] at eqn
  rw [eqn]
  simp [roster,List.flatMap_map,keys,List.filterMap_eq_flatMap_toList]

/-- In particular the source of every selected opaque box is an injectively
named entry of the actual distributed original-input directory. -/
theorem original_once : ((G₀).originalRows.map Prod.snd).Nodup := by
  rw [original_roster]
  apply List.Nodup.filterMap _ (List.nodup_finRange a)
  intro i j u left right
  exact ((entry.injective.isPartialInv u i).mp left).symm.trans ((entry.injective.isPartialInv u j).mp right)

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryOriginalInputs
section
/-! # Inputs for the original private-box directory of a packed history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Packing.Inherited FrozenTape SiteWords

/-- The two retained tape schemas and the input rows from which the packet
builder computes the directory of the original private boxes. -/
structure OriginalGeometry (entries cells : ℕ) where
  /-- Number of original site rows, including public site rows. -/
  nr : ℕ
  /-- Common upper bound on tags per tape row. -/
  cap : ℕ
  /-- Number of pin bits for each first-tape input. -/
  oldWidth : ℕ
  /-- Number of pin bits for each final binding input. -/
  tieWidth : ℕ
  /-- Type of row indices in the first tape schema. -/
  OldAT : Type
  /-- Type of input indices in the first tape schema. -/
  OldBT : Type
  /-- Type of row indices in the final binding schema. -/
  TieAT : Type
  /-- Type of input indices in the final binding schema. -/
  TieBT : Type
  /-- Arguments used by the cell-size and report columns. -/
  Scope : Type
  /-- Schema of the retained history rows. -/
  oldSchema : FrozenTape.Schema OldAT OldBT
  /-- Schema of the final binding rows. -/
  tieSchema : FrozenTape.Schema TieAT TieBT
  /-- Original site row occupied by each private transmission entry. -/
  inputEntry : Fin entries ↪ Fin nr
  /-- Public factor tables stored at the other original site rows. -/
  known : Fin nr → List (List CellSparse.Factor)
  /-- Every retained history row fits the common tag bound. -/
  oldCap : ∀ j, (oldSchema.tags j).length ≤ cap
  /-- Every final binding row fits the common tag bound. -/
  tieCap : ∀ j, (tieSchema.tags j).length ≤ cap
  /-- Source argument for the private-wire count at each cell. -/
  privateArgs : Fin (cells + 1) → Scope
  /-- Source arguments for the report digits at each cell. -/
  reportArgs : Fin (cells + 1) → List (List Scope)
  /-- Numeric value of a source argument. -/
  geometryArg : Scope → ℕ
  /-- Input assignment for the retained history rows. -/
  oldPins : Pins OldAT OldBT oldWidth → Bool
  /-- Input assignment for the final binding rows. -/
  tiePins : Pins TieAT TieBT tieWidth → Bool
  /-- Receiving cell of each original site row. -/
  originCell : Fin nr → Fin cells
  /-- Wire displacement for shifting the retained rows at each site. -/
  oldOff : Fin nr → ℕ
  /-- Box displacement for rebasing the retained rows at each site. -/
  oldBox : Fin nr → ℕ

/-- Build the packet directory, using the original transmission embedding to
distinguish a private box from a public table on each input row. -/
noncomputable def OriginalGeometry.directory {entries cells : ℕ} (g : OriginalGeometry entries cells) :
    SiteWords.Directory (Fin (roster g.nr g.oldSchema g.tieSchema).length) (Fin entries) (cells + 1) :=
  History.directory g.oldSchema g.tieSchema (originalBoxes g.inputEntry g.known) g.oldCap g.tieCap
    g.privateArgs g.reportArgs g.geometryArg g.oldPins g.tiePins g.originCell g.oldOff g.oldBox

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkReturn
section
/-! # Returning the root's work and extent at the scheduled row indices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.PublicCapacity PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {k oldV rootV newV w : ℕ}

/-- A public site state together with its work and extent words. -/
abbrev WithWidths (Geo : Type) (V w : ℕ) := Geo ⊕ (Fin V × Bool × Fin w)

/-- Read an assigned work or extent word without any gates. -/
noncomputable def assignedColumn {Geo : Type} [Fintype Geo] {V w : ℕ} (extent : Bool) :
    Frame (WithWidths Geo V w) (Fin V × Fin w) := Frame.initial fun z => .inr (z.1,extent,z.2)

private def geometryPin : (Fin k × X) ⊕ Y → (Fin k × WithWidths X oldV w) ⊕ WithWidths Y rootV w :=
  Sum.map (fun z => (z.1,.inl z.2)) Sum.inl

variable (geom : Frame ((Fin k × X) ⊕ Y) Z) (h : newV = rootV)

/-- Execute the terminal placement on the geometric inputs. Both width columns of its root
are returned at their scheduled row numbers by aliasing the root inputs. -/
noncomputable def returnFrame :
    Frame ((Fin k × WithWidths X oldV w) ⊕ WithWidths Y rootV w) (WithWidths Z newV w) :=
  (geom.subst (Frame.initial geometryPin)).withInput.select
    (Sum.elim Sum.inr (fun z => .inl (.inr (.inr (Fin.cast h z.1,z.2)))))

/-- Passing the two arrays through the post-frame has zero additional gate cost. -/
theorem returnFrame_size : (returnFrame (oldV := oldV) (w := w) geom h).size = geom.size := by simp [returnFrame]

variable (x : Fin k × WithWidths X oldV w → Bool) (y : WithWidths Y rootV w → Bool)

/-- The geometric columns use exactly the original terminal placement. -/
theorem returnFrame_geom (j : Z) : (returnFrame geom h).eval (Sum.elim x y) (.inl j) =
    geom.eval (Sum.elim (fun a => x (a.1,.inl a.2)) (y ∘ Sum.inl)) j := by
  have wire : (Frame.initial geometryPin).eval (Sum.elim x y) =
      Sum.elim (fun a : Fin k × X => x (a.1,.inl a.2)) (y ∘ Sum.inl) := by
    funext z; cases z <;> simp [geometryPin]
  simp only [returnFrame,Frame.select_eval,Sum.elim_inl,Frame.withInput_eval_inr,Frame.subst_eval,wire]

/-- The literal root bits are available at the successor's physical row number. -/
theorem returnFrame_width (i : Fin newV) (b : Bool) (j : Fin w) :
    (returnFrame geom h).eval (Sum.elim x y) (.inr (i,b,j)) = y (.inr (Fin.cast h i,b,j)) := by
  simp [returnFrame]

/-- Every occupied or vacant successor row carries the word from the identical terminal
directory row, after transporting the rectangle. -/
theorem returnFrame_covers {D : ℕ} {P : Type} {K : Type*} {bits : P → ℕ} {p : Pack D P bits K}
    {s : Shape} {E : ℕ} (hs : s = ⟨rootV,E⟩) (rows : Rows ⟨rootV,E⟩ p.layout)
    (n : p.layout.Site → ℕ) (b : Bool) (read : Covers rows.site n (assignedColumn b) y) :
    Covers (returnedRows (p := p) hs rows).site n (assignedColumn b)
      ((returnFrame geom (congrArg Shape.sites hs)).eval (Sum.elim x y)) := by
  subst s
  constructor
  · intro v
    simpa only [returnedRows,assignedColumn,Frame.initial_eval,returnFrame_width,Fin.cast_refl,id_eq] using read.live v
  · intro i hi
    simpa only [returnedRows,assignedColumn,Frame.initial_eval,returnFrame_width,Fin.cast_refl,id_eq] using read.hole i hi

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsArenaBounds
section
/-! # The sparse fragment emitter in the signed cell and cube allocation

Every geometry operand and physical receiving-cell pointer precedes the
quad arena. The populated raw-row count controls the number of stores.
Both types of emitted intervals refer to addresses inside the true cell
bank, and control word 29 precedes the first output store.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open BorderVNP.Cube Packing RoutingOutputs Diagonal.ExternalSew.Fragments
open VPVNP.BurstRAM

/-- The public routing arrays, host directory and bank allocation all precede
the fragment output. The entire emitted capacity fits before the bucket
headers, including the reserved terminal row. -/
theorem arena_order (a : SignedTaskArena.Layout) :
    a.cube.header.header ≤ a.fragments.quads ∧ a.cube.hostDirectory+2*a.cube.cells ≤ a.fragments.quads ∧
    a.cube.stop ≤ a.fragments.quads ∧
    a.fragments.quads+4*(2*a.cube.cables+a.cube.maxRows) ≤ a.fragments.limit := by
  let c := a.cube
  have stop : c.stop ≤ a.fragments.quads := by
    change c.stop ≤ CubeConstants.arenaEnd c.stop a.id
    dsimp only [CubeConstants.arenaEnd,CubeConstants.idBase]; omega
  have pair : c.records ≤ c.pairBase := by dsimp only [CubeArena.Layout.pairBase,TableLayout.reserveEnd]; omega
  have low := c.group_order.1
  have mid := c.separated.2.2.2.1
  have bank := c.separated.2.2.2.2.2
  have pairBank : c.pairBase ≤ c.cellBank := by dsimp only [CubeArena.Layout.cellBank]; omega
  refine ⟨low.trans (mid.trans (pairBank.trans (bank.trans stop))),pair.trans (pairBank.trans (bank.trans stop)),stop,?_⟩
  rw [a.fragments.footprint]
  change a.fragments.start+4*(2*c.cables+c.maxRows) ≤ a.fragments.start+
    7*(2*c.cables+c.maxRows+1)+4*c.cells+c.cells*a.p.scratchStride+1
  omega

/-- The actual contiguous geometry output puts all 37 controls before the
secondary cube header, from the native count of routing and suffix words. -/
theorem controls_before_header {fresh u k o b w m C J A tail : ℕ}
    (outputs : m*3+(RoutingOutputs.count m C J A+((C+(J+C))+(37+tail))) ≤ o) :
    let dest := GeometryAdvice.Allocation.dest fresh u k o b
    RoutingOutputs.controlsBase dest m C J A+37 ≤ GeometryAdvice.Allocation.stop fresh u k o b w := by
  intro dest
  dsimp only [controlsBase,bases,RoutingOutputs.count] at *
  unfold GeometryAdvice.Allocation.stop GeometryAdvice.Allocation.packed GeometryAdvice.Allocation.dense
  change dest+m*3+m*2+C+C+J*2+2*A+C+J+C+37 ≤ dest+o+_+_
  omega

/-- Any source within a populated cell's fixed-stride bank is below the
cube's end and therefore below the fragment output reservation. -/
theorem cell_address {a : CubeArena.Layout} {c slot : ℕ} (hc : c<a.cells) (hs : slot<a.cellStride) :
    a.cellBank+c*a.cellStride+slot < a.stop := by
  have h := Nat.mul_le_mul_right a.cellStride (Nat.succ_le_of_lt hc)
  rw [Nat.succ_mul] at h
  unfold CubeArena.Layout.stop; omega

/-- Physical bound of the real per-cell pointer, obtained from the native
cell writer for every label, independently of its owner's team. -/
theorem actual_cell_source (a : CubeArena.Layout) (mem : ℕ → ℕ)
    (bank : ∀ c<a.cells, mem (a.hostDirectory+2*c+1) = a.cellBank+c*a.cellStride)
    {c slot : ℕ} (hc : c<a.cells) (hs : slot<a.cellStride) :
    mem (a.hostDirectory+2*c+1)+slot < a.stop := by
  rw [bank c hc]; exact cell_address hc hs

variable {w head origin J A : ℕ} (a : SignedTaskArena.Layout) (mem : ℕ → ℕ)
local notation "c" => a.cube
local notation "H" => HostScatter.Layout.fromFrame head mem
local notation "f" => Layout.fromFrame head mem

/-- True decoded scalar layout and real row geometry suffice for the native
fragment emission. All source-array separations are consequences of the
geometry-before-cube and cube-before-fragment reservations. -/
theorem fits_in_arena
    (header : RoutingOutputs.Header head origin (c).cables (c).cells J mem)
    (control : mem (head+92) = controlsBase origin (c).cables (c).cells J A)
    (quad : mem (mem (head+92)+28) = a.controls 28) (hosts : mem (head+72) = (c).hostDirectory)
    (base : head+112 ≤ origin) (deliveries : mem (head+8)+7*mem (head+9) ≤ origin)
    (lower : controlsBase origin (c).cables (c).cells J A+37 ≤ (c).header.header)
    (limit : a.fragments.limit < 2^w) (rows : mem (head+9) ≤ (c).maxRows)
    (ends : ∀ i < (H).count, ∀ side, (H).width mem i ≠ 0 →
      (H).cell mem i side < (c).cells ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ (c).cellStride)
    (data : LabelIndex.Endpoints (LabelIndex.layout head mem) mem)
    (sizes : ∀ i<(c).cells, mem ((f).supplied+i) ≤ (c).cellStride)
    (bank : ∀ i<(c).cells, mem ((c).hostDirectory+2*i+1) = (c).cellBank+i*(c).cellStride) :
    (f).Fits w mem := by
  have headID : (f).host.frame = head := rfl
  have cable : (f).host.cables = origin := header.cables
  have cnt : (f).host.count = (c).cables := header.edges
  have cells : (f).cells = (c).cells := header.cells
  have ptr : (f).host.cells = (c).hostDirectory := hosts
  have dr : (f).deliveries+7*(f).count ≤ origin := deliveries
  have nrows : (f).count ≤ (c).maxRows := rows
  have ct : (f).control = controlsBase origin (c).cables (c).cells J A := control
  have qq : (f).quads = a.fragments.quads := quad.trans rfl
  have sup : (f).supplied = origin+(c).cables*3+2*(c).cables := by
    change (H).relative+2*(H).count = _
    rw [show (H).relative = (bases origin (c).cables (c).cells J).ends from header.ends,
      show (H).count = (c).cables from header.edges]
    rfl
  have before : (f).control+37 ≤ a.fragments.quads := ct ▸ lower.trans (arena_order a).1
  have geom : origin+(c).cables*3+2*(c).cables+(c).cells ≤ (f).control := by
    rw [ct]; dsimp only [controlsBase,bases]; omega
  have endQ := (arena_order a).2.2.2
  have quadFit : (f).quads+4*(2*(f).host.count+(f).count) ≤ 2^w := by rw [qq,cnt]; omega
  have high := (arena_order a).2.2.1
  have hostRoom := (arena_order a).2.1
  have dataCells (i : ℕ) (hi : i<(f).count) : ((f).row mem i).cell < (c).cells := by
    rw [← cells]
    simpa only [Layout.row,Layout.fromFrame,LabelIndex.layout,LabelIndex.deliveryAt,Nat.mul_comm 7 i] using data.deliveries i hi
  constructor
  · rw [headID]; omega
  · omega
  · rw [cable,cnt]; omega
  · omega
  · rw [sup,cells]; omega
  · rw [ptr,cells]; omega
  · exact quadFit
  · intro i hi side nonzero _
    rw [cells]; exact (ends i hi side nonzero).1
  · intro i hi; rw [cells]; exact dataCells i hi
  · intro i hi side nonzero _
    change (H).width mem i ≠ 0 at nonzero
    obtain ⟨ci,off⟩ := ends i hi side nonzero
    have offSmall : mem ((H).relative+2*i+side.toNat) < (c).cellStride := by omega
    change mem ((H).cells+2*((H).cell mem i side)+1)+mem ((H).relative+2*i+side.toNat) < 2^w
    rw [show (H).cells = (c).hostDirectory from hosts]
    exact (actual_cell_source (c) mem bank ci offSmall).trans_le (by omega)
  · intro i hi q hq
    let row := (f).row mem i
    have ci : row.cell < (c).cells := dataCells i hi
    change live (fun j => mem ((f).supplied+j)) (fun j => mem ((f).host.cells+2*j+1)) row = some q at hq
    unfold live at hq
    split at hq
    next h =>
      cases Option.some.inj hq
      change mem ((f).host.cells+2*row.cell+1)+row.slot < 2^w
      rw [ptr]
      have bankFit := actual_cell_source (c) mem bank ci (h.1.trans_le (sizes row.cell ci))
      exact bankFit.trans_le (by omega)
    next => contradiction
  · intro z input
    left
    rcases input with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · rw [cable,cnt] at h; omega
    · omega
    · rw [sup,cells] at h; omega
    · rw [ptr,cells] at h; omega
  · left; omega

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsPublishedRoom
section
/-! # Native fragment allocation from the genuine routing and cell publications

The raw delivery scan uses the compacted rows at the reserved base. The
geometry supplies the cable endpoint ordinals and all cell lengths. The
cube's cell-bank writer supplies the physical pointers. Every output then
fits under the one signed-task word bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open BorderVNP.Cube Packing Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open DiagonalTallyAllocation DiagonalResidueRAM GeometryAdvice

/-- The final signed high-water word bounds the whole sparse fragment arena. -/
theorem fragment_limit_le (a : SignedTaskArena.Layout) (w u v k : ℕ) :
    a.fragments.limit ≤ a.endAddress w u v k := by
  have pre : a.fragments.limit ≤ a.before.limit := by
    rw [a.before.footprint]; change a.before.start ≤ _; omega
  have middle : a.before.limit ≤ a.after.start := by
    change a.before.limit ≤ a.before.limit+3*a.cube.cells+7*a.cube.cells+
      a.p.scratchStride*a.cube.cells+a.p.burstStride*a.cube.cells
    omega
  have upper : a.after.start ≤ a.after.localBase := by
    rw [AfterTasks.localBase,a.after.footprint]; omega
  exact (pre.trans (middle.trans upper)).trans (by
    dsimp only [SignedTaskArena.Layout.endAddress,SignedTaskArena.Layout.entry,gateBase,
      SignedTaskArena.Layout.valuation,SignedTaskArena.Layout.tallyBits]; omega)

variable {w head J A s n d k D : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : SignedTaskArena.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cube.cables n a.cube.cells d k w σ) {x : σ → Bool}
    {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val = c.val)
    (fits : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (stride : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (raw profile gates words width W tail : ℕ)

local notation "firstFree" => raw+7*dir.candidates
local notation "origin" => Allocation.dest firstFree profile gates words width
local notation "geoEnd" => Allocation.stop firstFree profile gates words width W
local notation "control" => controlsBase origin a.cube.cables a.cube.cells J A

include rep codes fits stride
set_option maxHeartbeats 700000 in
/-- The actual preserved native routing and bank images discharge all
range and data-dependent source conditions for the fragment ISA program. -/
theorem fits_of_publication {geo input scheduled written mem : ℕ → ℕ} {readerIn readerGuess readerGates teams : ℕ}
    (word : a.endAddress W readerIn readerGuess readerGates < 2^W) (cube : a.cube.header.header = geoEnd)
    (complete : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+tail))) ≤ words)
    (header : RoutingOutputs.Header head origin a.cube.cables a.cube.cells J mem)
    (ctrl : mem (head+92)=control) (ctrl28 : mem (control+28)=a.controls 28)
    (base : head+112 ≤ raw) (rawAt : mem (head+8)=raw)
    (count : mem (head+9)=(dir.directory pp lp).length) (capacity : (dir.directory pp lp).length ≤ a.cube.maxRows)
    (host : mem (head+72)=a.cube.hostDirectory)
    (image : RoutingOutputs.Image F old ports x origin geo)
    (keep : ∀ z, origin ≤ z → z<origin+5*a.cube.cables+a.cube.cells → mem z=geo z)
    (axis : Fin (a.cube.n+1)) (assigned : CubeArena.DirectoryImage a.cube head control axis teams input scheduled written)
    (banks : ∀ c<a.cube.cells, mem (a.cube.hostDirectory+c*2+1) = written (a.cube.hostDirectory+c*2+1))
    (endpoints : LabelIndex.Endpoints (LabelIndex.layout head mem) mem) :
    (Layout.fromFrame head mem).Fits W mem := by
  have dataRoom := dir.directory_length_le pp lp
  have rawOrigin : firstFree ≤ origin := by dsimp only [Allocation.dest,Allocation.temp]; omega
  have limit := (fragment_limit_le a W readerIn readerGuess readerGates).trans_lt word
  have geometry := controls_before_header (fresh:=firstFree) (u:=profile) (k:=gates) (b:=width) (w:=W) complete
  have cable := FiniteEvaluator.CubeAllocation.host_ends_positive a.cube head mem N cell aux siteID edgeID portID F
    rep codes fits stride header image (fun z h₁ h₂ => keep z h₁ (by omega))
  apply fits_in_arena a mem header ctrl (ctrl ▸ ctrl28) host (by omega) (by rw [rawAt,count]; omega)
    (cube ▸ geometry) limit (count ▸ capacity) cable endpoints
  · intro i hi
    let j : Fin a.cube.cells := ⟨i,hi⟩
    have rel := header.ends
    have ctr := header.edges
    change mem (mem (head+87)+2*mem (head+7)+i) ≤ a.cube.cellStride
    rw [rel,ctr]
    have addr : (bases origin a.cube.cables a.cube.cells J).ends+2*a.cube.cables+i =
      (bases origin a.cube.cables a.cube.cells J).supplied+i := by dsimp only [bases]; omega
    rw [addr,keep _ (by dsimp only [bases]; omega) (by dsimp only [bases]; omega)]
    exact ((image.suppliedAt j).trans (SuppliedOffsets.cell_size N cell aux siteID edgeID portID F rep fits j)).le.trans (stride j)
  · intro c hc
    rw [Nat.mul_comm 2 c,banks c hc]
    exact (assigned.hostRows c hc).2

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketArena
section
/-! # Stable fragment bucket bounds and native control readback

The bucketer reads the populated count produced by the three native scans.
Its other operands refer to disjoint length-only reservations, which are
published by the same control vector as the fragment emitter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentArena

open Diagonal.ExternalSew.Fragments FragmentRows Packing.BottomReports.Writer

/-- The physical bucket view after the emitter sets the occupied count. -/
def Layout.bucket (l : Layout) (occupied : ℕ) : FragmentBucket.Layout :=
  ⟨l.quads,occupied,l.cells,l.pairs,l.triples,l.cursors⟩

/-- The allocated capacity separates all four regions for every possible
occupied count, including the empty stream. -/
theorem Layout.bucket_fits (l : Layout) {w n : ℕ} (bound : n≤2*l.cables+l.deliveries)
    (word : l.limit<2^w) : (l.bucket n).Fits w := by
  have cap : n < l.capacity := by unfold capacity; omega
  have term := l.footprint
  have literal : 4<2^w := by
    have : 1≤l.capacity := by unfold capacity; omega
    omega
  have after : l.cursors+l.cells ≤ l.limit := by dsimp only [limit,counts,external]; omega
  have qt : l.quads+4*n ≤ l.pairs := by dsimp only [pairs]; omega
  have pt : l.pairs+2*l.cells ≤ l.triples := by rfl
  have tc : l.triples+3*n ≤ l.cursors := by dsimp only [cursors]; omega
  refine ⟨literal,?_,?_,?_,?_,?_,after.trans word.le,Or.inl qt,Or.inl ?_,Or.inl ?_,
    Or.inl pt,Or.inl ?_,Or.inl tc⟩ <;> dsimp only [bucket] <;> omega

/-- Words below the quads survive the emitter except for its single
publication at control word 29. -/
theorem image_below (f : FragmentRows.Layout) (m : ℕ → ℕ) (z : ℕ)
    (lo : z<f.quads) (ne : z≠f.control+29) : f.image m z=m z := by
  rw [FragmentRows.Layout.image,Function.update_of_ne ne,write_outside _ _ _ _ (Or.inl lo)]

/-- The native post-emitter bucket takes its count from the true compact
stream and its addresses from the preserved fixed allocation controls. -/
theorem bucket_after_emitter (a : SignedTaskArena.Layout) (m : ℕ → ℕ) {head ctl w u v k : ℕ}
    (ptr : m (head+92)=ctl) (words : ∀ i : Fin 37, m (ctl+i.val) = a.controls i.val)
    (low : head+112≤ctl) (below : ctl+37 ≤ a.fragments.quads)
    (cables : (FragmentRows.Layout.fromFrame head m).host.count = a.cube.cables)
    (raw : m (head+9) ≤ a.cube.maxRows) (high : a.endAddress w u v k < 2^w) :
    let f := FragmentRows.Layout.fromFrame head m
    let b := a.fragments.bucket (f.stream m).length
    b.Fits w ∧ b.Header head ctl (f.image m) ∧ head+92<2^w ∧ ctl+33<2^w := by
  intro f b
  have control : f.control=ctl := ptr
  have quad : f.quads=a.fragments.quads := by
    change m (m (head+92)+28)=_
    rw [ptr]
    exact (words (28 : Fin 37)).trans rfl
  have room := (fragment_limit_le a w u v k).trans_lt high
  have total : (f.stream m).length ≤ 2*f.host.count+f.count := by
    simpa only [FragmentRows.Layout.stream,List.length_map,List.length_range] using
      stream_length f.host m (fun c => m (f.supplied+c)) ((List.range f.count).map (f.row m))
  have cableCount : f.host.count = a.cube.cables := cables
  have cnt : f.count≤a.cube.maxRows := raw
  have real : b.Fits w := a.fragments.bucket_fits (by change _ ≤ 2*a.cube.cables+a.cube.maxRows; omega) room
  have keep (i : Fin 37) (h : i.val≠29) : f.image m (ctl+i.val) = a.controls i.val := by
    rw [image_below,words]
    · have hi := i.isLt; omega
    · omega
  have point : f.image m (head+92) = ctl := by rw [image_below,ptr] <;> omega
  have num : f.image m (ctl+29)=(f.stream m).length := control ▸ f.image_count m
  have ord := FragmentRows.arena_order a
  refine ⟨real,⟨point,(keep 28 (by decide)).trans rfl,num,(keep 30 (by decide)).trans rfl,
    (keep 31 (by decide)).trans rfl,(keep 32 (by decide)).trans rfl,(keep 33 (by decide)).trans rfl⟩,?_,?_⟩ <;> omega

end RoutingISA.FragmentArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsBucketProgram
section
/-! # The native sparse emitter and stable bucketer on one physical memory image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM Diagonal.ExternalSew.Fragments

/-- Consecutive linked stages of the physical cell-input preparation. -/
def emitBucket : Code := program.seq FragmentBucket.program

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
variable (a : SignedTaskArena.Layout) (ctl u v k : ℕ)
local notation "mem" => readings m
local notation "head" => readings pub 0
local notation "f" => Layout.fromFrame head mem
local notation "b" => FragmentArena.Layout.bucket (SignedTaskArena.Layout.fragments a) (List.length (Layout.stream f mem))

/-- All genuine quadruples are collected and scattered on the same physical memory.
The proof exposes the actual intermediate trace and the image it produced. Its
dynamic occupied row count and the six bucketer operands come from that image. -/
theorem emitBucket_run (fit : (f).Fits w mem) (ptr : mem (head+92) = ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val) = a.controls i.val) (low : head+112 ≤ ctl)
    (below : ctl+37 ≤ a.fragments.quads) (cables : (f).host.count = a.cube.cables)
    (raw : mem (head+9) ≤ a.cube.maxRows) (cellCount : mem (head+11) = a.cube.cells)
    (high : a.endAddress w u v k < 2^w) :
    BoundedRun pub mac emitBucket s m (287+19*a.cube.cells+294*(2*a.cube.cables+a.cube.maxRows))
      (fun z => ∃ es r mr, Runs pub mac program s m es r mr ∧ readings mr=(f).image mem ∧
        traceCost es ≤ 256*(2*(f).host.count+(f).count+1) ∧
        FragmentBucket.Result b (Layout.bucketTag fit b rfl cellCount.symm)
          (fun i => fieldValue (Layout.bucketRow f mem b rfl i)) (.ofWords r mr) z) := by
  have cells : (b).cells=(f).cells := cellCount.symm
  have base : (b).quads=(f).quads := by
    change a.fragments.quads = mem (mem (head+92)+28)
    rw [ptr]
    exact (words ⟨28,by decide⟩).symm
  obtain ⟨es,r,mr,emit,et,read⟩ := program_run pub mac s m f rfl fit
  change readings mr = (f).image mem at read
  obtain ⟨bounds,header,fr,cr⟩ := FragmentArena.bucket_after_emitter a mem ptr words low below cables raw high
  have inp := Layout.bucket_input fit b base rfl cells
  obtain ⟨fs,t,mt,sc,st,result⟩ := FragmentBucket.program_runs pub mac r mr b _ _ head ctl bounds
    (read ▸ inp) rfl (read ▸ header) fr cr
  refine ⟨es++fs,t,mt,.seq emit sc,?_,es,r,mr,emit,read,et,result⟩
  have occupied : ((f).stream mem).length ≤ 2*(f).host.count+(f).count := by
    simpa only [Layout.stream,List.length_map,List.length_range] using
      stream_length (f).host mem (fun c => mem ((f).supplied+c)) ((List.range (f).count).map ((f).row mem))
  change (f).count ≤ a.cube.maxRows at raw
  change traceCost fs ≤ 31+19*a.cube.cells+38*((f).stream mem).length at st
  rw [Transmission.cost_append]
  omega

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsBucketStored
section
/-! # Reading each cell's actual sparse exterior from the published directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Diagonal.ExternalSew.Fragments

variable {l : Layout} {m : ℕ → ℕ} {w : ℕ} (fit : l.Fits w m)
variable (b : FragmentBucket.Layout) (count : b.rows=(l.stream m).length) (cells : b.cells=l.cells)
local notation "tag" => l.bucketTag fit b count cells
local notation "row" => l.bucketRow m b count

/-- Enumerating the physically published ordinals gives the producer's true source list. -/
theorem Layout.bucket_enumeration (l : Layout) (m : ℕ → ℕ) (b : FragmentBucket.Layout)
    (count : b.rows=(l.stream m).length) : List.ofFn (l.bucketRow m b count)=l.stream m := by
  rw [List.ofFn_congr count]
  exact List.ofFn_get (l.stream m)

/-- The actual global cell's original dense supplied pointer, width, compact header and
report suffix determine the native sparse exterior writer's row. -/
def Layout.bucketOwned (data : ℕ → ℕ → Bool) (c : Fin b.cells) (tail : List Bool) : SparseExterior.Owned :=
  ⟨c.val,m (l.host.cells+2*c.val+1),FragmentBucket.start tag c.val,
    ⟨m (l.supplied+c.val),spans (l.stream m) data c.val,tail⟩⟩

/-- A bucket result publishes the ordinal and number of the true source spans of the cell. -/
theorem Layout.bucket_header {before z : NatState} (data : ℕ → ℕ → Bool) (c : Fin b.cells)
    (result : FragmentBucket.Result b tag (fun i => fieldValue (row i)) before z) :
    z.mem (b.pairs+2*c.val)=FragmentBucket.start tag c.val ∧
      z.mem (b.pairs+2*c.val+1)=(spans (l.stream m) data c.val).length :=
  SparseExterior.Native.cell_header row data c _ (l.bucket_enumeration m b count) (fun _ => rfl) result

/-- The sorted memory supplies every physical triple of the cell's genuine source stream.
The individual live and report bits are read from the same memory as the triples. -/
theorem Layout.bucket_stored {before : NatState} {t : Bank w} {mt : Memory w}
    (data : ℕ → ℕ → Bool) (c : Fin b.cells) (tb : ℕ) (tail : List Bool)
    (result : FragmentBucket.Result b tag (fun i => fieldValue (row i)) before (.ofWords t mt))
    (read : ∀ q ∈ l.stream m, q.cell=c.val → ∀ j : Fin q.width, readings mt (q.source+j.val)=(data q.cell (q.start+j.val)).toNat)
    (report : CompactWrite.Source mt tb tail) :
    SparseExterior.Native.Stored mt (b.triples+3*FragmentBucket.start tag c.val) tb
      (spans (l.stream m) data c.val) tail := by
  apply SparseExterior.Native.stored_from_bucket row data c _ (l.bucket_enumeration m b count)
    (fun _ => rfl) result _ tb tail report
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hm,owner⟩ := List.mem_filter.mp hq
  exact Quad.span_reads _ _ _ (read q hm (of_decide_eq_true owner))

/-- The joined emitter and bucketer preserve each preceding physical word other
than the emitter's count publication. This applies to the original data lanes and the
guessed report suffix, as well as earlier header and task arrays. -/
theorem Layout.preserved_before_quads {before z : NatState} (image : before.mem=l.image m)
    (result : FragmentBucket.Result b tag (fun i => fieldValue (row i)) before z)
    (a : ℕ) (clear : a≠l.control+29) (low : a<l.quads)
    (separate : l.quads≤b.pairs ∧ l.quads≤b.triples ∧ l.quads≤b.cursors) : z.mem a=m a := by
  rw [result.other a (Or.inl (low.trans_le separate.1)) (Or.inl (low.trans_le separate.2.1))
    (Or.inl (low.trans_le separate.2.2)),image]
  exact FragmentArena.image_below l m a low clear

/-- Populate the native per-owned-cell traversal input from the actual stable bucket
result and the original dense task and header words. -/
theorem Layout.bucket_initial {before : NatState} {t : Bank w} {mt : Memory w}
    (data : ℕ → ℕ → Bool) (c : Fin b.cells) (tail : List Bool) (batch : SparseExterior.Layout)
    (i : ℕ) (pair : batch.pairs=b.pairs) (triple : batch.triples=b.triples)
    (result : FragmentBucket.Result b tag (fun j => fieldValue (row j)) before (.ofWords t mt)) :
    let o := Layout.bucketOwned fit b count cells data c tail
    readings mt (batch.six+6*i)=c.val → readings mt (batch.six+6*i+2)=o.field.width →
    readings mt (batch.tasks+7*i+2)=o.dense → readings mt (batch.tasks+7*i+3)=o.field.width+tail.length →
    (∀ q ∈ l.stream m, q.cell=c.val → ∀ j : Fin q.width, readings mt (q.source+j.val)=(data q.cell (q.start+j.val)).toNat) →
    CompactWrite.Source mt (o.dense+o.field.width) tail → o.Fits batch i w →
    SparseExterior.Ordered o.field.width 0 o.field.spans →
    SparseExterior.Native.Room w (batch.triples+3*o.first) (o.dense+o.field.width) (o.dest batch)
      o.field.bytes.length o.field.spans o.field.tail →
    o.Initial batch i mt := by
  intro o num width base size read report bound order room
  obtain ⟨first,length⟩ := Layout.bucket_header fit b count cells data c result
  refine ⟨⟨num,width,base,size,?_,?_⟩,?_,bound,order,room⟩
  · exact pair ▸ first
  · exact pair ▸ length
  · exact triple ▸ Layout.bucket_stored fit b count cells data c (o.dense+o.field.width) tail result read report

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end
