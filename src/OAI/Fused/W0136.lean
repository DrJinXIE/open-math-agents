-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0078
import OAI.Fused.W0125
import OAI.Fused.W0130
import OAI.Fused.B0360
import OAI.Fused.W0123
import OAI.Fused.W0113
import OAI.Fused.W0124
import OAI.Fused.W0129
import OAI.Fused.W0053
import OAI.Fused.W0108
import OAI.Fused.W0086
import OAI.Fused.W0052a
import OAI.Fused.W0089b

-- SOURCE OAI.Computability.BorderVNP.PackedTerminalStagedSewnImage
section
/-! # Chronological site readback on the same staged bus as the signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork PackedHistoryCircuit.TerminalCells
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies=R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "lane" => groupedLane G V hV groups copies count
local notation "params" => (⟨R,r,G.program.length+t,link,g,V⟩ : FieldExport.Params)
local notation "room" => gridRoom G hV
local notation "out" => FieldExport.finalLayout params h
local notation "rowPort" => (finProdFinEquiv : Fin groups × Fin V ≃ Fin (groups*V)).toEmbedding
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ Geo : Type} [Fintype σ] [Fintype Geo] {s C k w : ℕ}
    (F : Fields s old (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ) (present : Fin old → σ)
    (S : Format) (siteID : N.Site ↪ Fin s) (oldEdge : N.Edge ↪ Fin old)
    {a : ℕ} (oldPort : (Fin groups × Fin V) ↪ Fin a) (progs : Site.Programs N)
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "B" => FieldExport.fields F params name
local notation "raw" => physicalOperands G hV count hg small F name present
local notation "key" => (siteID.trans F.sites).trans Fin.valEmbedding
local notation "restored" => sewnPrograms N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room)
    h.groupOwner (h.groupAligned hg room) oldEdge oldPort edge port progs

/-- The final signed emitter reads its genuine post-sewing chronological tape on
the bus with the new per-site extents. The public fragment compiler still reads
the old geometry columns and their real occupation bits on this bus. -/
theorem staged_terminal_joint_image {Γ : Type} [Fintype Γ] (src : Frame Γ (σ ⊕ Bool)) (input : Γ → Bool) (y : S.Output Geo s w w → Bool)
    (zero : src.eval input (.inr false)=false) (capacity : groups*V=a) (same : ∀ p, (finProdFinEquiv p).val=(oldPort p).val)
    (previous : Views.EndpointData N F siteID oldEdge rowPort (src.eval input ∘ Sum.inl))
    (post : Views.EndpointData out B siteID edge port (src.eval input))
    (occupied : ∀ i, src.eval input (.inl (present i)) = true ↔ i ∈ Set.range oldEdge)
    (history : S.schema.Image (fun z => y (.inr z)) key (fun v => (progs v).program))
    (widths : ∀ v b, value (fun j => y (.inl (.inr (siteID v,b,j)))) =
      if b then (progs v).program.size else (progs v).program.work)
    (fit : ∀ v, (progs v).program.size + incoming out v < 2^w) (one : 1 < 2^w) :
    (S.schema.append (Sewn.schema (2*old+6*(R+1)*V) w)).Image
      ((stagedHistory (Sewn.terminalHistory S F.sites raw)).eval (Sum.elim ((stagedSource B src).eval input) y)) key (fun v => ((restored) v).program) := by
  rw [stagedHistory_eval (Sewn.terminalHistory S F.sites raw) B src input y]
  exact terminal_joint_image G hV count N h hg small F name present S siteID oldEdge oldPort progs
    (src.eval input) y zero capacity same previous post occupied history widths fit one

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSignedEmitterCost
section
/-! # Full gate and output-bit count for the signed terminal packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs
open VPVNP.VerifierNetwork GeometryFrameEncoding CellPacketGeometry CellPacketGeometry.LiveWords
open CellPacketGeometry.History CellPacketGeometry.History.Native Packing.Inherited.FrozenTape CellSparse.Packet
open Shortening.PublicCapacity Packing.Inherited

variable {Γ Z H Row Payload : Type} [Fintype Γ] [Fintype Z] [Fintype H] [Fintype Row] [Fintype Payload]
  {s m n C d k w L J v cap dh qa : ℕ}
  (F : Fields s m n C d k w (Z ⊕ Bool)) (hk : k ≤ w) (old : Fin J → Fin s)
  (source : Frame Γ (Z ⊕ Bool)) (keep : Frame Γ H) (controls : Fin v → Fin (2^w))
  (S : Schema Row Payload) (boxes : Fin s → List (Source.Box (Fin J))) (arena stride gap desc g digits : ℕ)
  (occupied : Fin m → Z ⊕ Bool) (portUsed : Fin n → Bool)
  (historyTape : Frame ((Z ⊕ Bool) ⊕ H) (Pins Row Payload dh)) (valid : Z ⊕ Bool)
local notation "rows" => 1+CellAddressCircuit.count s m n C+J+n
local notation3 (prettyPrint := false) "feed₀" => Terminal.feeds (s:=⟨s,m⟩) F occupied portUsed boxes historyTape
  (SignedFields.liveFrame F boxes old arena stride gap desc g digits) valid
local notation3 (prettyPrint := false) "lastTape" => FinalTies.tieSchema m n w
local notation3 (prettyPrint := false) "rep₀" => FinalReports.Spare.reports (C:=C) (g:=g) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "priv₀" => FinalReports.Spare.priv (C:=C) (g:=g) (digits:=digits) (E:=Fin J)
variable (sh : ∀ r, (S.tags r).length ≤ cap) (th : ∀ r, ((FinalTies.tieSchema m n w).tags r).length ≤ cap)
  (hd : dh ≤ qa) (ht : d ≤ qa) (room : s<2^qa) (croom : C<2^k) (hs : ∀ r, S.width r ≤ w)
  (hl : ∀ r, (FinalTies.tieSchema m n w).width r ≤ w)
local notation3 (prettyPrint := false) "tpl" => template S lastTape boxes sh th priv₀ rep₀
variable (base : Fin (roster s S (FinalTies.tieSchema m n w)).length → Fin (C+1))
  (pointer : Fin J → (template S (FinalTies.tieSchema m n w) boxes sh th
    (FinalReports.Spare.priv (C:=C) (g:=g) (digits:=digits) (E:=Fin J)) FinalReports.Spare.reports).Fields)
  (pad : (roster s S (FinalTies.tieSchema m n w)).length < 2^qa) (dest header : ℕ)
local notation3 (prettyPrint := false) "packet" => (feed₀).ordered S lastTape boxes sh th priv₀ rep₀ hd ht room croom hs hl base pointer pad dest header

variable (fieldSource : Frame ((Z ⊕ Bool) ⊕ H) (FinalReports.Spare.Field C g digits (Fin J) × Fin w))
local notation3 (prettyPrint := false) "feedAny" => Terminal.feeds (s:=⟨s,m⟩) F occupied portUsed boxes historyTape fieldSource valid
local notation3 (prettyPrint := false) "packetAny" => (feedAny).ordered S lastTape boxes sh th priv₀ rep₀ hd ht room croom hs hl base pointer pad dest header

/-- Retaining the tape charges its gates once for any physical report field
frame satisfying the shared scalar bound. -/
theorem retainedReport_bits (bound : Terminal.ReportFieldBound ⟨s,m⟩ n C J d k w g digits fieldSource.size)
    (widths : d ≤ L ∧ k ≤ L ∧ w ≤ L ∧ Nat.clog 2 rows ≤ L)
    (wa : qa ≤ L) (wp : (tpl).publicDepth ≤ L) (wd : (tpl).chunkDepth ≤ L) (wb : (tpl).recordDepth ≤ L)
    (wh : Nat.clog 2 ((roster s S lastTape).length+(C+1)) ≤ L)
    (wl : Nat.clog 2 ((s+1)+(roster s S lastTape).length) ≤ L) :
    let o := Total (tpl).publicDepth (tpl).chunkDepth
    let out := m*3+(RoutingOutputs.count m C J n+((C+(J+C))+(v+o)))
    let emit := Retained.emitter F hk old id (Retained.privateControls F old controls packetAny) source keep
    emit.size+out*w ≤ source.size+keep.size+historyTape.size+
      (10020000*rows+16008100*sourceVolume S lastTape boxes rep₀+v)*(L+1)^3 := by
  let vol := sourceVolume S lastTape boxes rep₀
  intro o out emit
  let view := (packetAny).subst (Frame.initial (Sum.elim id (fun _ : H => Sum.inr false)))
  have routing := full_size_le F hk old (id : Fin n → Fin n) view (R:=rows) le_rfl widths
  have shares : emit.size = source.size+keep.size+(full F hk old id (withPrivateViews F old view)).size := by
    dsimp only [emit]
    rw [Retained.emitter_size,Retained.privateControls_size]
    simp [RoutingOutputs.full,withPrivateViews,view]
    omega
  have viewSize : view.size=(packetAny).size := by simp [view]
  have ordered := (feedAny).ordered_cubic S lastTape boxes sh th priv₀ rep₀ hd ht room croom hs hl base pointer pad dest header
    L widths.2.1 widths.2.2.1 wa wp wd wb wh wl
  have produce := Terminal.reportFeeds_size (s:=⟨s,m⟩) F occupied portUsed boxes historyTape valid S g digits fieldSource bound L widths
  have volume : o ≤ 1280*vol := (tpl).output_linear.trans
    ((Nat.mul_le_mul_left 20 (publicVolume_le_source S lastTape boxes sh th priv₀ rep₀)).trans_eq (by ring))
  have arity : out ≤ 3*rows+v+o := by
    dsimp only [out]
    rw [Nat.mul_comm m 3]
    exact output_count (v:=v) (o:=o) (R:=rows) le_rfl
  have hcube : w ≤ (L+1)^3 := by nlinarith only [widths.2.2.1,Nat.zero_le (L^3),Nat.zero_le (L^2)]
  have bits : out*w ≤ (3*rows+v+1280*vol)*(L+1)^3 :=
    Nat.mul_le_mul (arity.trans (Nat.add_le_add_left volume _)) hcube
  have gateSum : 15000*rows*(L+1)^3+16006010*vol*(L+1)^3+(10000000*rows+100*vol)*(L+1)^3+
      (3*rows+v+1280*vol)*(L+1)^3 ≤ (10020000*rows+16008100*vol+v)*(L+1)^3 := by
    calc
      _ = (10015003*rows+16007390*vol+v)*(L+1)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  change (feedAny).history.size+(feedAny).binding.size+(feedAny).table.size+(feedAny).field.size ≤
    historyTape.size+(10000000*rows+100*vol)*(L+1)^3 at produce
  change (packetAny).size ≤ (feedAny).history.size+(feedAny).binding.size+(feedAny).table.size+(feedAny).field.size+
    16006010*vol*(L+1)^3 at ordered
  change emit.size+out*w ≤ source.size+keep.size+historyTape.size+(10020000*rows+16008100*vol+v)*(L+1)^3
  omega

set_option maxHeartbeats 1400000 in
/-- The actual signed emitter pays for the chronological source, prior
field computation, retained pins, and every physical output bit. It uses the
routing, pointer, binding and report frames on the supplied physical fields,
including when the staged fields have been widened to the terminal word. -/
theorem retainedSigned_bits (widths : d ≤ L ∧ k ≤ L ∧ w ≤ L ∧ Nat.clog 2 rows ≤ L)
    (wa : qa ≤ L) (wp : (tpl).publicDepth ≤ L) (wd : (tpl).chunkDepth ≤ L) (wb : (tpl).recordDepth ≤ L)
    (wh : Nat.clog 2 ((roster s S lastTape).length+(C+1)) ≤ L)
    (wl : Nat.clog 2 ((s+1)+(roster s S lastTape).length) ≤ L) :
    let o := Total (tpl).publicDepth (tpl).chunkDepth
    let out := m*3+(RoutingOutputs.count m C J n+((C+(J+C))+(v+o)))
    let emit := Retained.emitter F hk old id (Retained.privateControls F old controls packet) source keep
    emit.size+out*w ≤ source.size+keep.size+historyTape.size+
      (10020000*rows+16008100*sourceVolume S lastTape boxes rep₀+v)*(L+1)^3 := by
  exact retainedReport_bits F hk old source keep controls S boxes g digits occupied portUsed historyTape valid
    sh th hd ht room croom hs hl base pointer pad dest header
    (SignedFields.liveFrame (H:=H) F boxes old arena stride gap desc g digits)
    (Terminal.signedReportFieldBound (s:=⟨s,m⟩) (H:=H) F boxes old arena stride gap desc g digits) widths wa wp wd wb wh wl

end PackedHistoryCircuit.TerminalCells

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

/-- Convert the actual measured signed packet bound to a single rectangular
polylogarithmic charge. The output word may have the processor's larger power
of the logarithm, while the chronological input retains its compact width. -/
theorem signedEmitter_charge {emit out w hist mult shared R H vol v L : ℕ}
    (A B K v₀ d j t : ℕ) (rpos : 1 ≤ R) (hpos : 1 ≤ H)
    (measured : emit+out*w ≤ shared+(10020000*R+16008100*vol+v)*(L+1)^3)
    (source : shared ≤ (mult-1)*hist+B*R*H^t) (hm : 1 ≤ mult)
    (volume : vol ≤ A*R*H^d) (control : v ≤ v₀) (width : L ≤ K*H^j) :
    hist+emit+out*w ≤ mult*hist+((10020000+16008100*A+v₀)*(K+1)^3+B)*R*H^(max (d+3*j) t) := by
  have hp (i : ℕ) : 1 ≤ H^i := Nat.one_le_pow _ _ hpos
  have rle : R ≤ R*H^d := Nat.le_mul_of_pos_right _ (hp _)
  have c : v ≤ v₀*(R*H^d) := control.trans (Nat.le_mul_of_pos_right _ (rpos.trans rle))
  have lhs : 10020000*R+16008100*vol+v ≤ (10020000+16008100*A+v₀)*R*H^d := by
    calc
      _ ≤ 10020000*(R*H^d)+16008100*(A*R*H^d)+v₀*(R*H^d) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ rle) (Nat.mul_le_mul_left _ volume)) c
      _ = _ := by ring
  have hi : L+1 ≤ (K+1)*H^j := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_le_add width (hp _)
  let coeff := (10020000+16008100*A+v₀)*(K+1)^3
  have rhs : (10020000*R+16008100*vol+v)*(L+1)^3 ≤ coeff*R*H^(d+3*j) := by
    apply (Nat.mul_le_mul lhs (Nat.pow_le_pow_left hi 3)).trans_eq
    dsimp only [coeff]
    rw [pow_add,mul_pow,←pow_mul,Nat.mul_comm j 3]
    ring
  have total := rhs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (le_max_left (d+3*j) t)))
  have rest := Nat.mul_le_mul_left (B*R) (Nat.pow_le_pow_right hpos (le_max_right (d+3*j) t))
  have counts : hist+(mult-1)*hist=mult*hist := by
    rw [Nat.add_comm,←Nat.succ_mul]
    exact congrArg (·*hist) (by omega)
  change hist+emit+out*w ≤ mult*hist+(coeff+B)*R*H^(max (d+3*j) t)
  rw [Nat.add_mul,Nat.add_mul]
  omega

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSignedGridEmitterCost
section
/-! # The complete widened signed packet emitter on its actual frozen grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.Inherited Packing.SewnField
open Packing.CellAddressCircuit Packing.Inherited.FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Shortening.PublicCapacity VPVNP.VerifierNetwork PackedHistoryCircuit.Normalized.SelectedSchedule
open GeometryFrameEncoding CellPacketGeometry CellPacketGeometry.LiveWords CellPacketGeometry.History
open CellPacketGeometry.History.Native CellSparse.Packet Packing.RoutingOutputs
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200

variable {I X Geo Move : Type} [Fintype I] [Fintype X] [Fintype Geo] [Fintype Move]
    {R r t pins link inner n tiles groups copies : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (htiles : 0 < tiles) (mult : groups*copies=R+1)
    (hg : 0<blockWidth (r*n) tiles) (small : blockWidth (r*n) tiles ≤ link)
    (shape : Shape) {q d C b w J reserve : ℕ} (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)
    (cf : C ≤ 2^b) (fmt : Format) (read : RouteRows.Pins Move q (d+1) shape.sites shape.edges w → Geo)
    (vf : shape.sites ≤ 2^w) (host width : Fin (groups*tiles) → ℕ) (mark : ℕ → ℕ → ℕ)

local notation "live" => (R+1)*tiles
local notation "p" => (⟨R,r,G.program.length+t,link,blockWidth (r*n) tiles,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "F" => TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=shape.edges)
  vf cf host width
local notation3 (prettyPrint := false) "B" => FieldExport.fields F p mark
local notation3 (prettyPrint := false) "primary" => frozenPrimary (X:=X) (reserve:=reserve) enum number cf fmt read
local notation3 (prettyPrint := false) "source" => stagedSource B (FieldExport.withSewnFields primary)
local notation3 (prettyPrint := false) "saved" => Retained.Terminal.saved (X:=X) (reserve:=reserve) (Geo:=Geo)
  (a:=shape.sites) (w:=w) (d:=w) fmt

variable (present : Fin shape.edges → Wires Move q d shape.sites shape.edges w b)
local notation3 (prettyPrint := false) "raw" => Grid.physicalOperands G htiles mult hg small F mark present
local notation3 (prettyPrint := false) "past" => stagedHistory (s:=shape.sites) (w:=w)
  (Sewn.terminalHistory (Geo:=Geo) fmt (F).sites raw)

variable {L native v cap qa : ℕ} (extend : w ≤ native) (owner : b ≤ native)
    (old : Fin J → Fin shape.sites) (controls : Fin v → Fin (2^native))
    (boxes : Fin shape.sites → List (Source.Box (Fin J))) (arena stride gap desc g digits : ℕ)
    (occupied : Fin (shape.edges+4*(R+1)*tiles) → StagedWires (Wires Move q d shape.sites shape.edges w b) shape.sites w)
    (portUsed : Fin ((R+1)*tiles) → Bool) (valid : StagedWires (Wires Move q d shape.sites shape.edges w b) shape.sites w)

local notation3 (prettyPrint := false) "schema₀" => fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w)
local notation3 (prettyPrint := false) "final₀" => FinalTies.tieSchema (shape.edges+(p).slots) live native
local notation3 (prettyPrint := false) "priv₀" => FinalReports.Spare.priv (C:=C) (g:=g) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "report₀" => FinalReports.Spare.reports (C:=C) (g:=g) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "fields₀" => Fields.widenWidths (stagedFields B) extend (Sum.inr false)
local notation3 (prettyPrint := false) "feed₀" => Terminal.feeds (s:=⟨shape.sites,shape.edges+(p).slots⟩)
  fields₀ occupied portUsed boxes past (SignedFields.liveFrame fields₀ boxes old arena stride gap desc g digits) valid
variable (hs : ∀ j, ((fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w)).tags j).length≤cap)
  (hf : ∀ j, ((FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native).tags j).length≤cap)
  (depth : w≤qa) (sites : shape.sites<2^qa) (cells : C<2^b)
  (sw : ∀ j, (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w)).width j≤native)
  (fw : ∀ j, (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native).width j≤native)
local notation3 (prettyPrint := false) "tpl₀" => template schema₀ final₀ boxes hs hf priv₀ report₀
local notation3 (prettyPrint := false) "items₀" => roster shape.sites schema₀ final₀
variable (base : Fin (roster shape.sites (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w))
    (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native)).length → Fin (C+1))
  (pointer : Fin J → (template (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w))
    (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native) boxes hs hf
    (FinalReports.Spare.priv (C:=C) (g:=g) (digits:=digits) (E:=Fin J)) FinalReports.Spare.reports).Fields)
  (pad : (roster shape.sites (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w))
    (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native)).length < 2^qa) (dest header : ℕ)
local notation3 (prettyPrint := false) "packet₀" => (feed₀).ordered schema₀ final₀ boxes hs hf priv₀ report₀ depth depth
  sites cells sw fw base pointer pad dest header

/-- Cable triples, routing outputs, private site controls and the signed
packet are consecutive blocks of the returned public word array. -/
def signedGridOutputCount (cables cells original liveCount controls packetWords : ℕ) : ℕ :=
  cables*3 + (RoutingOutputs.count cables cells original liveCount +
    ((cells+(original+cells))+(controls+packetWords)))

/-- The single native terminal emission frame. Its routing inputs and saved
initial verifier were fixed before the public histogram word is supplied. -/
noncomputable abbrev signedGridEmitter :
    Frame ((X ⊕ Fin reserve) ⊕ fmt.Output Geo shape.sites w w)
      (Fin (signedGridOutputCount (shape.edges+(p).slots) C J live v (Total (tpl₀).publicDepth (tpl₀).chunkDepth)) × Fin native) :=
  Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packet₀) source saved

variable (fieldSource : Frame
  (StagedWires (Wires Move q d shape.sites shape.edges w b) shape.sites w ⊕ fmt.Output Geo shape.sites w w)
  (FinalReports.Spare.Field C g digits (Fin J) × Fin native))
local notation3 (prettyPrint := false) "feedAny" => Terminal.feeds (s:=⟨shape.sites,shape.edges+(p).slots⟩)
  fields₀ occupied portUsed boxes past fieldSource valid
local notation3 (prettyPrint := false) "packetAny" => (feedAny).ordered schema₀ final₀ boxes hs hf priv₀ report₀ depth depth
  sites cells sw fw base pointer pad dest header
local notation3 (prettyPrint := false) "reportBudget" => Terminal.ReportFieldBound ⟨shape.sites,shape.edges+(p).slots⟩
  live C J w b native g digits fieldSource.size

/-- Frozen geometry, retained history, and an installed terminal field frame
as one physical array of packet words. -/
noncomputable abbrev reportGridEmitter :
    Frame ((X ⊕ Fin reserve) ⊕ fmt.Output Geo shape.sites w w)
      (Fin (signedGridOutputCount (shape.edges+(p).slots) C J live v (Total (tpl₀).publicDepth (tpl₀).chunkDepth)) × Fin native) :=
  Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packetAny) source saved

omit [Fintype I] in
/-- All returned gates and bits of a widened frozen grid using a measured
scalar field frame on the selected staged wires. -/
theorem reportGridEmitter_bits (fieldBound : reportBudget) (key : keyWidth q (d+1) ≤ L) (short : w≤L) (bits : native≤L)
    (logs : Nat.clog 2 (routingRows shape C J live) ≤ L)
    (wa : qa≤L) (wp : (tpl₀).publicDepth≤L) (wd : (tpl₀).chunkDepth≤L) (wb : (tpl₀).recordDepth≤L)
    (wh : Nat.clog 2 ((items₀).length+(C+1))≤L) (wl : Nat.clog 2 ((shape.sites+1)+(items₀).length)≤L) :
    let o := Total (tpl₀).publicDepth (tpl₀).chunkDepth
    let output := signedGridOutputCount (shape.edges+(p).slots) C J live v o
    let emit := Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packetAny) source saved
    emit.size+output*native ≤
      (11920000*routingRows shape C J live+16008100*sourceVolume schema₀ final₀ boxes report₀+v)*(L+1)^3 := by
  intro o output emit
  let rows := routingRows shape C J live
  have same : 1+CellAddressCircuit.count shape.sites (shape.edges+(p).slots) live C+J+live=rows := by
    dsimp only [rows,routingRows,FieldExport.Params.slots]; rw [Nat.mul_assoc 4]
  have cost := retainedReport_bits fields₀ owner old source saved controls schema₀ boxes g digits
    occupied portUsed past valid hs hf depth depth sites cells sw fw base pointer pad dest header fieldSource fieldBound
    ⟨short,owner.trans bits,bits,same ▸ logs⟩ wa wp wd wb wh wl
  have sourceCost := signedGridSource_size (X:=X) (reserve:=reserve) G htiles mult hg small shape enum number cf fmt read
    vf host width mark present key (owner.trans bits) short logs
  change emit.size+output*native ≤ (source).size+(saved).size+(past).size+
    (10020000*(1+CellAddressCircuit.count shape.sites (shape.edges+(p).slots) live C+J+live)+16008100*sourceVolume schema₀ final₀ boxes report₀+v)*(L+1)^3 at cost
  rw [same] at cost
  exact cost.trans ((Nat.add_le_add_right sourceCost _).trans_eq (by dsimp only [rows]; ring))

omit [Fintype I] in
/-- A measured report frame, the retained frozen source and all output words
fit a single fixed multiple of the actual routing row count. -/
theorem reportGridEmitter_charge (fieldBound : reportBudget) (H E A controlsCap : ℕ) (hpos : 1 ≤ H) (nv : native = H^(E+2))
    (key : keyWidth q (d+1) ≤ native) (logs : Nat.clog 2 (routingRows shape C J live) ≤ native)
    (wa : qa ≤ native) (wp : (tpl₀).publicDepth ≤ native) (wd : (tpl₀).chunkDepth ≤ native)
    (wb : (tpl₀).recordDepth ≤ native) (wh : Nat.clog 2 ((items₀).length+(C+1)) ≤ native)
    (wl : Nat.clog 2 ((shape.sites+1)+(items₀).length) ≤ native)
    (volume : sourceVolume schema₀ final₀ boxes report₀ ≤ A*routingRows shape C J live*H^(max 2 (E+2)))
    (controlsFit : v ≤ controlsCap) :
    let output := signedGridOutputCount (shape.edges+(p).slots) C J live v (Total (tpl₀).publicDepth (tpl₀).chunkDepth)
    let emit := Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packetAny) source saved
    emit.size+output*native ≤ (8*(11920000+16008100*A+controlsCap))*routingRows shape C J live*H^(4*(E+2)) := by
  intro output emit
  have built := reportGridEmitter_bits (X:=X) (reserve:=reserve) G htiles mult hg small shape enum number cf fmt read
    vf host width mark present extend owner old controls boxes g digits occupied portUsed valid
    hs hf depth sites cells sw fw base pointer pad dest header fieldSource fieldBound key extend le_rfl logs wa wp wd wb wh wl
  let rows := routingRows shape C J live
  let vol := sourceVolume schema₀ final₀ boxes report₀
  let u := E+2
  change emit.size+output*native ≤ (11920000*rows+16008100*vol+v)*(native+1)^3 at built
  have xp : max 2 (E+2) = u := max_eq_right (by omega)
  rw [xp] at volume
  have nonzero : 1 ≤ rows := by dsimp only [rows,routingRows]; omega
  have huge : rows ≤ rows*H^u := Nat.le_mul_of_pos_right _ (Nat.pow_pos hpos)
  have ctrl : v ≤ controlsCap*(rows*H^u) := controlsFit.trans (Nat.le_mul_of_pos_right _ (nonzero.trans huge))
  have mass : 11920000*rows+16008100*vol+v ≤ (11920000+16008100*A+controlsCap)*rows*H^u := by
    calc
      _ ≤ 11920000*(rows*H^u)+16008100*(A*rows*H^u)+controlsCap*(rows*H^u) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ huge) (Nat.mul_le_mul_left _ volume)) ctrl
      _ = _ := by ring
  have room : native+1 ≤ 2*H^u := by
    change native+1 ≤ 2*H^(E+2)
    rw [nv]
    have hpow : 0 < H^(E+2) := Nat.pow_pos hpos
    omega
  refine built.trans ((Nat.mul_le_mul mass (Nat.pow_le_pow_left room 3)).trans_eq ?_)
  change (11920000+16008100*A+controlsCap)*rows*H^u*(2*H^u)^3 =
    (8*(11920000+16008100*A+controlsCap))*rows*H^(4*u)
  rw [mul_pow,←pow_mul,show 4*u=u+u*3 by omega,pow_add]
  ring

omit [Fintype I] in
/-- All gates and output bits of the physically staged signed terminal. The
short tape words, new extents and original pointers share the same emitter
with the stable four-slot routing rows and the full native-width packet. -/
theorem signedGridEmitter_bits (key : keyWidth q (d+1) ≤ L) (short : w≤L) (bits : native≤L)
    (logs : Nat.clog 2 (routingRows shape C J live) ≤ L)
    (wa : qa≤L) (wp : (tpl₀).publicDepth≤L) (wd : (tpl₀).chunkDepth≤L) (wb : (tpl₀).recordDepth≤L)
    (wh : Nat.clog 2 ((items₀).length+(C+1))≤L) (wl : Nat.clog 2 ((shape.sites+1)+(items₀).length)≤L) :
    let o := Total (tpl₀).publicDepth (tpl₀).chunkDepth
    let output := signedGridOutputCount (shape.edges+(p).slots) C J live v o
    let emit := Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packet₀) source saved
    emit.size+output*native ≤
      (11920000*routingRows shape C J live+16008100*sourceVolume schema₀ final₀ boxes report₀+v)*(L+1)^3 := by
  exact reportGridEmitter_bits (X:=X) (reserve:=reserve) G htiles mult hg small shape enum number cf fmt read
    vf host width mark present extend owner old controls boxes g digits occupied portUsed valid
    hs hf depth sites cells sw fw base pointer pad dest header
    (SignedFields.liveFrame fields₀ boxes old arena stride gap desc g digits)
    (Terminal.signedReportFieldBound (s:=⟨shape.sites,shape.edges+(p).slots⟩) fields₀ boxes old arena stride gap desc g digits)
    key short bits logs wa wp wd wb wh wl

omit [Fintype I] in
/-- The actual emitter and its written bits satisfy the charge used to
reserve the geometry table. The exponent pays for the full native report words
and all three powers of the real gate word width, uniformly in its values. -/
theorem signedGridEmitter_charge (H E A controlsCap : ℕ) (hpos : 1 ≤ H) (nv : native = H^(E+2))
    (key : keyWidth q (d+1) ≤ native) (logs : Nat.clog 2 (routingRows shape C J live) ≤ native)
    (wa : qa ≤ native) (wp : (tpl₀).publicDepth ≤ native) (wd : (tpl₀).chunkDepth ≤ native)
    (wb : (tpl₀).recordDepth ≤ native) (wh : Nat.clog 2 ((items₀).length+(C+1)) ≤ native)
    (wl : Nat.clog 2 ((shape.sites+1)+(items₀).length) ≤ native)
    (volume : sourceVolume schema₀ final₀ boxes report₀ ≤ A*routingRows shape C J live*H^(max 2 (E+2)))
    (controlsFit : v ≤ controlsCap) :
    let output := signedGridOutputCount (shape.edges+(p).slots) C J live v (Total (tpl₀).publicDepth (tpl₀).chunkDepth)
    let emit := Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packet₀) source saved
    emit.size+output*native ≤ (8*(11920000+16008100*A+controlsCap))*routingRows shape C J live*H^(4*(E+2)) := by
  exact reportGridEmitter_charge (X:=X) (reserve:=reserve) G htiles mult hg small shape enum number cf fmt read
    vf host width mark present extend owner old controls boxes g digits occupied portUsed valid
    hs hf depth sites cells sw fw base pointer pad dest header
    (SignedFields.liveFrame fields₀ boxes old arena stride gap desc g digits)
    (Terminal.signedReportFieldBound (s:=⟨shape.sites,shape.edges+(p).slots⟩) fields₀ boxes old arena stride gap desc g digits)
    H E A controlsCap hpos nv key logs wa wp wd wb wh wl volume controlsFit

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSignedEmitter
section
/-! # The fixed public signed terminal packet for the selected cover and copy counts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies : ℕ}
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ] {reserve : ℕ}
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d

local notation "w" => 60*logWidth r n
local notation "sh" => boundaryShape S (d+1) T
local notation "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) w fmt T
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "J" => (fan S)^T * tiles
local notation "g₁" => inputBlockWidth r n axes d
variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (extend : 60*logWidth r n ≤ packetWidth)
    (dir : Directory.Layout) (number : e.Entry → ℕ) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (ownerFits : k ≤ packetWidth)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J → Fin (sh).sites)
local notation3 (prettyPrint := false) "schema₁" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) w)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((sh).edges+4*(R+1)*tiles) ((R+1)*tiles) packetWidth

variable {qbits tagCap control : ℕ} (arena stride gap desc gadgets digits : ℕ) (controls : Fin control → Fin (2^packetWidth))
    (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
    (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits) (dest hdr : ℕ)

local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "tpl₁" => template schema₁ final₁ boxes₁ hs hf priv₁ reports₁

open private oldWire from OAI.Fused.W0109p1

/-- The complete signed terminal emitter before choosing private verifier
assignments, a chart, a history index or any return from the native RAM.
Original ports use their static row ordinals, the spare cell is the default
owner, and each original key points to its signed descriptor-address column. -/
noncomputable abbrev frozenPacketEmitter :
    Frame ((σ ⊕ Fin reserve) ⊕ (epochFmt).Output (Boundary.Pins S (d+1) (boundaryShape S (d+1)) w T) (sh).sites w w)
      (Fin (signedGridOutputCount ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles) control
        (Total (tpl₁).publicDepth (tpl₁).chunkDepth)) × Fin packetWidth) :=
  signedGridEmitter (X := σ) (reserve := reserve) (Move := allowedMoves (Cube D) S.budget)
    actual (show 0 < tiles from Fintype.card_pos) count hg short sh (factorEnum D) cellNumber cf epochFmt id
    vf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁) (attachedName offs copies) FinalTies.routePresent
    extend ownerFits old₁ controls boxes₁ arena stride gap desc gadgets digits
    (fun i => oldWire (FinalTies.sewnPresent (fieldSewParams actual axes d) FinalTies.routePresent i))
    (fun _ => true) (.inr true) hs hf keyFits sitesFit (Nat.lt_trans (Nat.lt_succ_self cells) keysFit)
    sw (fun _ => le_rfl) (fun _ => Fin.last cells) (fun j => .inl (.inr j)) pad
    (Retained.packetBase dest ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles) control) hdr

local notation3 (prettyPrint := false) "first" => frozenPacketEmitter (reserve := reserve) S G order position σ actual count
  cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit
  sw pad dest hdr
local notation3 (prettyPrint := false) "o₁" => signedGridOutputCount ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles)
  control (Total (tpl₁).publicDepth (tpl₁).chunkDepth)
local notation3 (prettyPrint := false) "pre" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "raw" => FieldExport.fields pre (fieldSewParams actual axes d) (attachedName offs copies)
local notation3 (prettyPrint := false) "route₀" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFmt
local notation3 (prettyPrint := false) "extent₀" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFmt true
local notation3 (prettyPrint := false) "primary" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₀ extent₀)
local notation3 (prettyPrint := false) "signedSource" => stagedSource raw primary
local notation3 (prettyPrint := false) "signedFields" => Fields.widenWidths (stagedFields raw) extend (Sum.inr false)

variable (bankLayout : CellBanks.Layout) (bundleBits : ℕ)
    (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "banks" => ({ bankLayout with cells := cells } : CellBanks.Layout)
local notation3 (prettyPrint := false) "valid" => VPVNP.VerifierNetwork.Frame.initial (fun _ : Unit => Sum.inr true)
local notation3 (prettyPrint := false) "headers" => BottomReports.BundleSort.headerBanks banks signedFields bundleBits old₁
  desc gap shapes valid

/-- The complete geometry output consumed by the signed public preparation.
The existing cell packet keeps every address. The following two contiguous
banks give the native six-word bundle scanner its sorted payload and inverse
marker ranks. Their shape and their inputs are fixed before the public guess. -/
noncomputable abbrev frozenPacketWithBundles :
    Frame ((σ ⊕ Fin reserve) ⊕ (epochFmt).Output (Boundary.Pins S (d+1) (boundaryShape S (d+1)) w T) (sh).sites w w)
      (Fin (o₁+(2^bundleBits+2^bundleBits)) × Fin packetWidth) :=
  Retained.appendWords first ((headers).subst signedSource)

omit [Fintype Edge] in
/-- The native table can be compiled with the all-zero literal wiring before
its own emitted addresses are installed. Replacing the literal and the
interior wire map at this arity leaves the entire emitted frame equal. -/
theorem frozenPacketWithBundles_program
    (next : Wiring R r rTime rPins ell rInner n Wire) (program : next.program=actual.program) :
    frozenPacketWithBundles (reserve := reserve) S G order position σ next count cellNumber vf cf hg short
      extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit sw
      pad dest hdr bankLayout bundleBits shapes =
    frozenPacketWithBundles (reserve := reserve) S G order position σ actual count cellNumber vf cf hg short
      extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit sw
      pad dest hdr bankLayout bundleBits shapes := by
  cases actual
  cases next
  cases program
  rfl

omit [Fintype Edge] in
/-- Every complete native return retains the signed cell packet at its old
addresses and publishes the two actual stable header sort banks directly
after the packet's last word. Reading these arrays also applies when later
private cells reject. -/
theorem frozenPacketWithBundles_paths {Y : Type} [Fintype Y] {active guess time₂ hw : ℕ}
    (hist : Frame (σ ⊕ Y) ((epochFmt).Output (Boundary.Pins S (d+1) (boundaryShape S (d+1)) w T) (sh).sites w w ⊕ Unit))
    (ord : Y ≃ Fin active) (fit : active≤reserve) (x : σ → Bool) (word : Fin reserve → Bool)
    {code : Code} {pub : Arg → Word hw} {mac : TeamOpcode.Macros hw 8}
    {bank : RoutingISA.Bank hw} {mem : Memory hw} {ok : Prop} {resident : (Fin guess → Bool) → Memory hw → Prop}
    (paths : ProfilePaths code guess pub mac bank mem ok time₂ dest (emittedWords hist ord fit
      (frozenPacketWithBundles (reserve:=reserve) S G order position σ actual count cellNumber vf cf hg short extend
        dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit sw pad dest hdr
        bankLayout bundleBits shapes) x word) resident) :
    ProfilePaths code guess pub mac bank mem ok time₂ dest (emittedWords hist ord fit first x word) resident ∧
      ∀ (run : Returns code pub mac bank mem) (i : Fin (2^bundleBits+2^bundleBits)),
        let out := Retained.branch hist ord fit x word
        let headerInput := BottomReports.BundleSort.source cells bundleBits (BottomReports.BundleSort.geometryHeaders
          signedFields old₁ desc (BottomReports.BundleSort.bankConfig banks gap valid) shapes)
        readings run.val.2.2 (Retained.packetBase dest ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles) control+
          Total (tpl₁).publicDepth (tpl₁).chunkDepth + i.val) =
            value (fun z => (CellPacketGeometry.geometry headerInput).eval ((signedSource).eval out) (.inl (i,z))) := by
  obtain ⟨ordinary,headersOut⟩ := ProfilePaths.split_headerBanks hist ord fit x word first signedSource banks signedFields
    old₁ desc gap shapes valid paths
  refine ⟨ordinary,fun run i => ?_⟩
  have addr : Retained.packetBase dest ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles) control+
      Total (tpl₁).publicDepth (tpl₁).chunkDepth = dest+o₁ := by
    dsimp only [signedGridOutputCount,Retained.packetBase,RoutingOutputs.controlsBase,RoutingOutputs.bases,RoutingOutputs.count]
    omega
  rw [addr]
  exact headersOut run i

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenEmitterWiring
section
/-! # Fixing the emitted gate list before the physical literals are chosen -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies : ℕ}
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ] {reserve : ℕ}
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d

local notation "w" => 60*logWidth r n
local notation "sh" => boundaryShape S (d+1) T
local notation "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) w fmt T
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "J" => (fan S)^T * tiles
local notation "g₁" => inputBlockWidth r n axes d
variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (extend : 60*logWidth r n ≤ packetWidth)
    (dir : Directory.Layout) (number : e.Entry → ℕ) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (ownerFits : k ≤ packetWidth)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J → Fin (sh).sites)
local notation3 (prettyPrint := false) "schema₁" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) w)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((sh).edges+4*(R+1)*tiles) ((R+1)*tiles) packetWidth

variable {qbits tagCap control : ℕ} (arena stride gap desc gadgets digits : ℕ) (controls : Fin control → Fin (2^packetWidth))
    (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
    (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits) (dest hdr : ℕ)

local notation3 (prettyPrint := false) "emitter" G' => frozenPacketEmitter (reserve := reserve) S G order position σ G'
  count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls
  hs hf keyFits sitesFit keysFit sw pad dest hdr

omit [Fintype Edge] in
/-- Every gate and output pin of the emitter is fixed before the late wiring is
filled. Changing its literal bits, pin alphabet or interior wire data preserves
the public program as long as the common validator prefix is the same. -/
theorem frozenPacketEmitter_congr_program {rPins' rInner' : ℕ} {Wire' : Type}
    (other : Wiring R r rTime rPins' ell rInner' n Wire') (same : other.program=actual.program) :
    (emitter other) = (emitter actual) := by
  cases actual with
  | mk program₁ literal₁ interior₁ fit₁ =>
    cases other with
    | mk program₂ literal₂ interior₂ fit₂ =>
      change program₂=program₁ at same
      subst program₂
      rfl

variable (bankLayout : CellBanks.Layout) (bundleBits : ℕ)
    (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "allWords" G' => frozenPacketWithBundles (reserve := reserve) S G order position σ G'
  count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls
  hs hf keyFits sitesFit keysFit sw pad dest hdr bankLayout bundleBits shapes

omit [Fintype Edge] in
/-- Both appended sorted banks and the primary cell program can be frozen
before filling any task or valuation literal. The pin alphabet and the type
of private wires may also change when the final wiring is deployed. -/
theorem frozenPacketWithBundles_congr_program {rPins' rInner' : ℕ} {Wire' : Type}
    (other : Wiring R r rTime rPins' ell rInner' n Wire') (same : other.program=actual.program) :
    (allWords other) = (allWords actual) := by
  cases actual with
  | mk program₁ literal₁ interior₁ fit₁ =>
    cases other with
    | mk program₂ literal₂ interior₂ fit₂ =>
      change program₂=program₁ at same
      subst program₂
      rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNativeInputs
section
/-! # Actual child wires, clipping operands and normalized old incidence fields of the joint native node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w
local notation3 (prettyPrint := false) "oldHeader" => header.nested k V i.val
local notation3 (prettyPrint := false) "nextHeader" => (oldHeader).parallel k (V i.val)
variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
    (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool) (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit))
    (bound : ℕ → ℕ) (previous : ∀ j, Read header leaf bound i.val S (c j) (old j) (y j))
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "p" => raw (fun j => (c j).val.placed)
local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)
local notation3 (prettyPrint := false) "slot" => (st).slot.trans (finCongr (r.installed i c).capacity).toEmbedding
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf (i.val+1)
local notation3 (prettyPrint := false) "words" => (fun z : Fin k × geo i.val => (c z.1).val.words z.2)
local notation3 (prettyPrint := false) "basePin" => geoPin (path := path) (last := last) (high := high)
  (V := V) (E := E) (w := w) (k := k) i S

/-- Canonical old child arrays and actual histogram words used in the physical node. -/
noncomputable def assignment : input → Bool :=
  Sum.elim (fun z => y z.1 z.2) (NamedReceipt.word (st) (r.fits i c) q)

local notation3 (prettyPrint := false) "a₀" => assignment r i S c q y
local notation3 (prettyPrint := false) "x" => (sourceWith r i S next).eval a₀
local notation3 (prettyPrint := false) "x₀" => (Shared.front (O) basePin next).eval a₀

include previous in
/-- The projection used by the selected front reads exactly the child's certified geometric output. -/
theorem input_geometry : a₀ ∘ basePin = words := funext fun z => congrFun (previous z.1).widths.geometry z.2

include previous in
/-- The complete shared input contains the very selected population frame for these true children. -/
theorem selected_image : x ∘ Shared.selected = (O).frame.eval words := by
  have hg := input_geometry r i S header leaf c q old y bound previous
  funext z
  exact (Shared.source_selected (O) basePin next a₀ z).trans (congrArg (fun u => (O).frame.eval u z) hg)

include previous in
/-- The native pre-stage has one represented old endpoint directory. All old
holes now read as zero-width rows, including those with an arbitrary unused
population width in the measured frame. -/
theorem old_endpoints (base : (PortTable.mk np leaf header).Widths bits w) :
    Views.EndpointData (p).layout (oldFields r i S header rect fits) site slot port x := by
  have hg := input_geometry r i S header leaf c q old y bound previous
  have read : x₀ ∘ Shared.operand = (O).frame.eval words := by
    funext z
    change (Shared.front (O) basePin next).eval a₀ (.inr (.inl z)) = _
    simp only [Shared.front,Frame.withInput_eval_inr,parallelFrame_eval_inl,Frame.subst_eval]
    have h := funext fun u => Frame.initial_eval basePin a₀ u
    rw [show (Frame.initial basePin).eval a₀ = a₀ ∘ basePin from h,hg]
  obtain ⟨_,dummy,ready⟩ := r.frozen_ready i c Shared.operand x₀ read
  let oldPorts := Parallel.nestedPorts k leaf i.val
  have widths₀ := header.nested_widths leaf k V base i.val
  have before := Ports.raw_parallel (fun j => (c j).val.placed) (fun j => (c j).val.names.sites) oldPorts oldHeader
    (fun j => (previous j).widths.ports) widths₀
  have got := OldFields.represented (mapPins Shared.operand (O).pop) (mapColumns Shared.operand (O).col)
    (rawFit e (rect i) (fits i))
    (nextHeader).host (nextHeader).width e p (st).bin (st).positive (O).code (r.directorySeed i) site slot port
    dummy x₀ ready before.attach before.size (widths₀.parallel k (V i.val)).fit before.hole
  have mask : x = (OldFields.frame (mapPins Shared.operand (O).pop) (mapColumns Shared.operand (O).col)).eval x₀ := by
    funext z; exact Frame.subst_eval _ _ _ _
  rw [mask]
  exact got

include previous in
/-- On these actual inputs the selected counts give both the measured block
number and the separate multiplicity of each entry of the true histogram. -/
theorem count_words (a : A i) (u : Option (Fin e.count)) :
    value (fun j => (operands r i S hm).counts.eval x (a,u,j)) = u.elim ((st).matched a) (q a).val := by
  have read := selected_image r i S header leaf c q old y next bound previous
  obtain ⟨perm,_,ready⟩ := r.frozen_ready i c Shared.selected x read
  have mul : 0 < widthMultiplier e := by unfold widthMultiplier; omega
  have hits := (operands r i S hm).histogram (p).layout (st).bin slot x ready.population
    (fun b => (Nat.le_mul_of_pos_left _ mul).trans_lt (ready.room b))
  cases u with
  | none => simpa only [Option.elim_none,Stage.matched_eq,perm] using hits.1 a
  | some u =>
    have eqn : (fun j => (operands r i S hm).counts.eval x (a,some u,j)) =
        fun j => NamedReceipt.word (st) (r.fits i c) q (a,u,j) := by
      funext j
      exact (hits.2 a u j).trans (Shared.source_input (O) basePin next a₀ (.inr (a,u,j)))
    rw [eqn]
    exact (NamedReceipt.word_value (st) (r.fits i c) q a u).symm

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNativeReturn
section
/-! # Returning the physical endpoint and occupancy columns from a named shortening step -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w
local notation3 (prettyPrint := false) "oldHeader" => header.nested k V i.val
local notation3 (prettyPrint := false) "nextHeader" => (oldHeader).parallel k (V i.val)
variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val)
    (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val)
    (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
    (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool)
    (next : Frame ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
      Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit))
    (names : ∀ j : Fin b, ProgramSchemas.Seeds path last high j → ℕ) (position : e.Entry → ℕ)
    (bound : ℕ → ℕ) (previous : ∀ j, Read header leaf bound i.val S (c j) (old j) (y j))
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "p" => raw (fun j => (c j).val.placed)
local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)
local notation3 (prettyPrint := false) "slot" => (st).slot.trans (finCongr (r.installed i c).capacity).toEmbedding
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf (i.val+1)
local notation3 (prettyPrint := false) "words" => (fun z : Fin k × geo i.val => (c z.1).val.words z.2)
local notation3 (prettyPrint := false) "basePin" => geoPin (path := path) (last := last) (high := high)
  (V := V) (E := E) (w := w) (k := k) i S

local notation3 (prettyPrint := false) "a₀" => assignment r i S c q y
local notation3 (prettyPrint := false) "x" => (sourceWith r i S next).eval a₀
local notation3 (prettyPrint := false) "current" => r.program.advance i c q
local notation3 (prettyPrint := false) "pr" => r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf names)
  position i c q old
local notation3 (prettyPrint := false) "sID" => siteRows e (st).input site (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim words (NamedReceipt.word (st) (r.fits i c) q)) ∘ Sum.inl
/-- The successor's checked routed fields and the two constant references
are exactly the corresponding pins in the shared gate list. -/
theorem returned_wires (returned : WidthRead header leaf bound (i.val+1) current pr (next.eval a₀ ∘ Sum.inl)) :
    x ∘ resultPin r i S = (Diagonal.ExternalSew.FieldExport.constants _).eval geom := by
  funext z
  rcases z with z|z
  · rw [Diagonal.ExternalSew.FieldExport.constants_eval]
    exact (Shared.source_widths (O) basePin next a₀ (.inl z)).trans
      ((congrFun returned.geometry z).trans (congrFun (r.geometry_words i c q).symm z))
  · rw [Diagonal.ExternalSew.FieldExport.constants_eval]
    exact Shared.source_literal (O) basePin next a₀ z

include previous in
/-- Every live cable and external port of the returned stage has its true
endpoint and width in the chosen source. Empty cable and port slots read zero. -/
theorem new_endpoints (base : (PortTable.mk np leaf header).Widths bits w)
    (returned : WidthRead header leaf bound (i.val+1) current pr (next.eval a₀ ∘ Sum.inl)) :
    Views.EndpointData ((st).result e q).pack.layout (newFields r i S header rect edgeRect fits)
      sID (r.resultCableRows i c q) port x := by
  have wires := returned_wires r i S header leaf c q old y next names position bound returned
  have small := header.nested_widths leaf k V base i.val
  exact r.sharedResultEndpoints i c q oldHeader (Parallel.nestedPorts k leaf i.val)
    (fun j => (previous j).widths.ports) small (fits i) (rect i) (edgeRect i) (resultPin r i S) x wires

/-- An enabled slot is exactly one of the physical output cables before
the second dense save of the selected stage. -/
theorem new_occupied (returned : WidthRead header leaf bound (i.val+1) current pr (next.eval a₀ ∘ Sum.inl))
    (a : Fin (edgeCapacity e (k*E i.val) (Fintype.card (A i)))) :
    x (newOccupied r i S edgeRect a) = true ↔ a ∈ Set.range (r.resultCableRows i c q) :=
  r.sharedResultOccupied i c q (edgeRect i) (resultPin r i S) x
    (returned_wires r i S header leaf c q old y next names position bound returned) a

/-- The actual returned owner code uses the site's scheduled numeric row. -/
theorem site_keys :
    (sID).trans ((newFields r i S header rect edgeRect fits).sites.trans Fin.valEmbedding) =
      (sID).trans Fin.valEmbedding := by
  apply DFunLike.ext
  intro v
  exact Ports.sharedResultSite ..

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNativeImage
section
/-! # Complete record readback on the genuine selected, measured inner node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

private theorem keepPins_image {I R B V : Type} {fi : Fintype I} {w : ℕ} {f₁ f₂ : Fintype (Pins R B w)}
    {raw : @Frame I (Pins R B w) fi f₁} {schema : Schema R B} {x : I → Bool} {key : V ↪ ℕ} {program : V → Site}
    (image : schema.Image (@Frame.eval I _ fi f₁ raw x) key program) :
    schema.Image (@Frame.eval I _ fi f₂ (keepPins raw (fun z => z)) x) key program := by
  rw [keepPins_eval]
  exact image

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w
local notation3 (prettyPrint := false) "oldHeader" => header.nested k V i.val
local notation3 (prettyPrint := false) "nextHeader" => (oldHeader).parallel k (V i.val)
variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
    (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool) (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit))
    (names : ∀ j : Fin b, ProgramSchemas.Seeds path last high j → ℕ) (position : e.Entry → ℕ)
    (bound : ℕ → ℕ) (previous : ∀ j, Read header leaf bound i.val S (c j) (old j) (y j))
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "p" => raw (fun j => (c j).val.placed)
local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)
local notation3 (prettyPrint := false) "slot" => (st).slot.trans (finCongr (r.installed i c).capacity).toEmbedding
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf (i.val+1)
local notation3 (prettyPrint := false) "words" => (fun z : Fin k × geo i.val => (c z.1).val.words z.2)
local notation3 (prettyPrint := false) "basePin" => geoPin (path := path) (last := last) (high := high)
  (V := V) (E := E) (w := w) (k := k) i S

local notation3 (prettyPrint := false) "a₀" => assignment r i S c q y
local notation3 (prettyPrint := false) "x" => (sourceWith r i S next).eval a₀
local notation3 (prettyPrint := false) "current" => r.program.advance i c q
local notation3 (prettyPrint := false) "pr" => r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf names)
  position i c q old
local notation3 (prettyPrint := false) "result" => nodeWith r i S header leaf rect edgeRect fits hm next
local notation3 (prettyPrint := false) "format₁" => ProgramSchemas.innerRound path last high k E np w i S
local notation3 (prettyPrint := false) "sID" => siteRows e (st).input site (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim words (NamedReceipt.word (st) (r.fits i c) q)) ∘ Sum.inl
local notation3 (prettyPrint := false) "factor" => (path.pattern i).record
local notation3 (prettyPrint := false) "T" => bound i.val
local notation3 (prettyPrint := false) "M" => InheritedBank.loadMultiplier e*factor*k*T
local notation3 (prettyPrint := false) "U" => (measured_population_cap (I := Cube D) (B := (path.pattern i).bins.Bin) e H).choose*(factor*k*T)

attribute [local irreducible] FrozenTape.Node.frame FrozenTape.Node.schema keepPins selectedPass carryFrame
  VPVNP.VerifierNetwork.Frame.eval roundSites siteRows

include previous in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The returned program's full sparse tape is installed on its physical site
names, together with the checked geometry, private widths and exact child bank
histories. The shared masked source and the emitted records are actual gates. -/
theorem readWith (base : (PortTable.mk np leaf header).Widths bits w) (positive : 0<T)
    (room : HookTape.sourceRoom e (0,false) M U < 2^w)
    (returned : WidthRead header leaf bound (i.val+1) current pr (next.eval a₀ ∘ Sum.inl)) :
    Read header leaf bound (i.val+1) format₁ current pr ((result).eval a₀ ∘ Sum.inl) := by
  have projections : ((result).eval a₀ ∘ Sum.inl) ∘ Sum.inl = next.eval a₀ ∘ Sum.inl :=
    funext (Shared.install_widths (O) basePin next (emit r i S header leaf rect edgeRect fits hm) a₀)
  constructor
  · rw [projections]
    exact returned
  have read := selected_image r i S header leaf c q old y next bound previous
  obtain ⟨perm,dummy,ready⟩ := r.frozen_ready i c Shared.selected x read
  have incoming := old_endpoints r i S header leaf rect fits c q old y next bound previous base
  have gotCounts := count_words r i S header leaf hm c q old y next bound previous
  have childPin (j : Fin k) (z : ww i.val) : x (Shared.input (.inl (j,.inl z))) = y j (.inl z) :=
    Shared.source_input (O) basePin next a₀ (.inl (j,.inl z))
  have childProof (j : Fin k) : WidthRead header leaf bound i.val (c j) (old j)
      (x ∘ (fun z : ww i.val => Shared.input (.inl (j,.inl z)))) := by
    rw [show (x ∘ (fun z : ww i.val => Shared.input (.inl (j,.inl z)))) = y j ∘ Sum.inl from funext (childPin j)]
    exact (previous j).widths
  obtain ⟨_,hw,he,hi⟩ := frozen_node_widths i c old header leaf bound x
    (fun j z => Shared.input (.inl (j,.inl z))) childProof
  have ends := new_endpoints r i S header leaf rect edgeRect fits c q old y next names position bound previous base returned
  have used := new_occupied r i S header leaf edgeRect c q old y next names position bound returned
  let fit₁ : siteCapacity e (k*V i.val) (Fintype.card (A i)) ≤ 2^w := (rect i).symm.le.trans (fits i)
  let fit₀ : V i.val ≤ 2^w := (Nat.le_mul_of_pos_left _ hk).trans
    (rawFit e (rect i) (fits i))
  let tapePin := fun z : Fin k × FrozenTape.Pins S.Rows S.Payload w => (Shared.input (.inl (z.1,.inr z.2)) : ctx)
  have childTape (j : Fin k) : S.schema.Image (fun z => x (tapePin (j,z))) ((c j).val.names.sites.trans Fin.valEmbedding)
      (fun v => (old j v).program) := by
    rw [show (fun z => x (tapePin (j,z))) = y j ∘ Sum.inr from funext fun z =>
      Shared.source_input (O) basePin next a₀ (.inl (j,.inr z))]
    exact (previous j).tape
  have carryOk := r.carried_tape i c q S.schema fit₀ fit₁ tapePin x old childTape
  have keys := site_keys r i S header rect edgeRect fits c
  have oldKeys : (sID).trans ((Fin.castLEEmb fit₁).trans Fin.valEmbedding) = (sID).trans Fin.valEmbedding :=
    DFunLike.ext _ _ fun _ => rfl
  rw [oldKeys,← keys] at carryOk
  let pass := operands r i S hm
  have clip : InheritedHook.ComputesCuts (m := m) (mapPins Shared.selected (O).pop) (O).code (st).perm pass.cut :=
    perm.symm ▸ pass.clips
  have hp (u) : portUsed (k := k) i leaf u = true ↔ u ∈ Set.range port := decide_eq_true_iff
  let selectedStage : Stage m (path.pattern i).bins.Bin (path.asPath.depth last high (i.val+1))
      (fun j => (c j).val.placed) := st
  have image := selectedStage.frozen_node_fixed (rows := k*E i.val) (sites := k*V i.val) (n := Fintype.card (A i))
    (np := Parallel.nestedCapacity k np (i.val+1)) e q (fun j => (old j).bankFields) (S.schema.parallel k) (r.installed i c).capacity
    (mapPins Shared.selected (O).pop) (mapColumns Shared.selected (O).col) (O).code (r.directorySeed i)
    site port dummy (oldFields r i S header rect fits) (newFields r i S header rect edgeRect fits)
    Shared.literal pass.counts pass.cut (carry r i S rect fits) (oldWord r i S false) (oldWord r i S true)
    (portUsed (k := k) i leaf) (newOccupied r i S edgeRect) (fun z => (old z.1 z.2).program) (names i) position
    hm H hk (r.installed i c).measure.some x (Shared.source_literal (O) basePin next a₀) ready clip incoming ends
    used gotCounts carryOk hw he hi (fun _ => Nat.le_add_right _ _) hp (r.installed i c).records positive
    (fun j => (previous j).widths.capacity) le_rfl le_rfl room
  dsimp only [selectedStage] at image
  rw [keys] at image
  dsimp only [pass,mapColumns] at image
  have final := r.fixed_installed_tape i c q leaf names position old (format₁).schema ((emit r i S header leaf rect edgeRect fits hm).eval x)
    (rect i) (edgeRect i) (by
      unfold emit
      apply keepPins_image
      have schemaEq : (format₁).schema = FrozenTape.Node.schema e (0,false) («A» := A i)
          (S.schema.parallel k) (k*E i.val) (Parallel.nestedCapacity k np (i.val+1)) w := by
        dsimp only [ProgramSchemas.innerRound,Format.round,Format.ofSchema,ProgramSchemas.Seeds]
        exact congrArg (fun ft : Fintype (A i) => @FrozenTape.Node.schema D m K _ e (0,false) (A i) ft _ _
          (S.schema.parallel k) (k*E i.val) (Parallel.nestedCapacity k np (i.val+1)) w) (Subsingleton.elim _ _)
      rw [schemaEq]
      dsimp only [SourcePath.namedView,SourcePath.NamedRun.resultCableRows]
      exact FrozenTape.Node.image_enumeration (l := (operands r i S hm).counts) (r := (operands r i S hm).counts) HEq.rfl image)
  have out : ((result).eval a₀ ∘ Sum.inl) ∘ Sum.inr = (emit r i S header leaf rect edgeRect fits hm).eval x :=
    funext (Shared.install_tape (O) basePin next (emit r i S header leaf rect edgeRect fits hm) a₀)
  rw [out]
  exact final

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNamedKernel
section
/-! # Installing the actual native geometry and work pass into the full named tape node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)

local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w
local notation3 (prettyPrint := false) "ports" => (header.nested k V i.val).parallel k (V i.val)

variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)

/-- The actual width-augmented geometric step on the old geometry, work and guessed digits. -/
noncomputable def widthStep : Frame input ((ww (i.val+1)) ⊕ Unit) :=
  (r.widthNode header rect fits i).subst (Frame.initial (Sum.map (fun z => (z.1,Sum.inl z.2)) id))

/-- Prepared measured words, successor geometry and earlier work/tape on their physical pins. -/
noncomputable def source : Frame input ctx := sourceWith r i S (widthStep r i S header rect fits)

/-- The complete selected geometry, work, record tape and bank flag on the genuine step. -/
noncomputable def node : Frame input
    ((ProgramSchemas.innerRound path last high k E np w i S).Output (geo (i.val+1)) (V (i.val+1)) w w ⊕ Unit) :=
  nodeWith r i S header leaf rect edgeRect fits hm (widthStep r i S header rect fits)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNamedSteps
section
/-! # Scheduling the complete native tape on the named inner history

The native node takes the current cumulative format and the actual histogram
digits. Reindexing its outputs to the successor format and its guess pins to
the named codec adds no gates. All inner children use their own history bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (base : Format)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (edgeRect : ∀ i : Fin b, E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w) (hm : 0 < m)
local notation3 (prettyPrint := false) "fmt" j => ProgramSchemas.inner src last high k E np w base j
local notation3 (prettyPrint := false) "geo" j => src.StatePins last high V E w j
local notation3 (prettyPrint := false) "pins" j => Format.Output (fmt j) (geo j) (V j) w w
local notation3 (prettyPrint := false) "guesses" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin)
  (src.asPath.depth last high) e.count (fun _ => w)
local notation3 (prettyPrint := false) "native" i => node r i (fmt (Fin.val i)) header leaf rect edgeRect fits hm

/-- Reuse the node's gates on the named codec's count pins and the recursively
specified successor format. -/
noncomputable def steps : Steps k b (fun j => pins j) guesses := fun j hj =>
  let i : Fin b := ⟨j,hj⟩
  let same := ProgramSchemas.inner_next src last high k E np w base i
  let back := cast (congrArg (fun F : Format => F.Output (geo (j+1)) (V (j+1)) w w) same)
  scheduled (native i) (pinEquiv (I := Cube D) (B := fun t => (src.pattern t).bins.Bin)
    (depth := src.asPath.depth last high) (e := e) (fun _ => w) i) back

/-- Neither change of names adds a gate to the actual full node. -/
theorem steps_size (i : Fin b) :
    (steps r base header leaf rect edgeRect fits hm i.val i.isLt).size = (native i).size :=
  scheduled_size ..

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI
end
