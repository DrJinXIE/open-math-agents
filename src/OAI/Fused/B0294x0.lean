-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0281x1
import OAI.Fused.B0283x0

-- SOURCE OAI.Computability.BorderVNP.TransmissionHeaderNative
section
/-! # The physical block and native copy of the whole common header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {L : WireLayout (R+1) r link}

/-- The list of field bits viewed as one full physical block header. -/
def headerBits {H : ℕ} (bits : List Bool) (fit : bits.length = H) (j : Fin H) : Bool :=
  bits[j.val]'(fit ▸ j.isLt)

/-- The exterior bit assignment for a completely specified common header and demand
payloads. Both legs use the same payload, and every unused exterior wire is zero. -/
noncomputable def exterior (L : WireLayout (R+1) r link) (bits : List Bool) (fit : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) : Exterior R r link → Bool :=
  L.exteriorEquiv.symm ⟨fun _ => headerBits bits fit,
    fun u _ p => payload (min u p.1) (max u p.1) p.2.val,fun _ => false⟩

/-- Every unordered block actually contains the entire same list, including its branch bit. -/
theorem exterior_header (L : WireLayout (R+1) r link) (bits : List Bool) (fit : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) (k : Block (R+1)) :
    (L.exteriorEquiv (exterior L bits fit payload)).broadcast k = headerBits bits fit := by
  simp [exterior]

/-- All physical routing, padding and header clauses hold, and they force this exterior
bit assignment uniquely. This includes an all-zero unit header and payload. -/
theorem exterior_unique (L : WireLayout (R+1) r link) (fixed : Block (R+1)) (bits : List Bool)
    (fit : bits.length = L.header) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    ∀ ext, Checks L.three L.width fixed (headerBits bits fit) high payload (L.exteriorEquiv ext) ↔
      ext = exterior L bits fit payload := by
  have valid : Checks L.three L.width fixed (headerBits bits fit) high payload
      (L.exteriorEquiv (exterior L bits fit payload)) := by
    unfold exterior
    rw [Equiv.apply_symm_apply]
    unfold Checks
    exact ⟨fun _ _ _ _ _ => rfl,rfl,fun _ _ _ _ => rfl,
      fun _ _ p => by simp [otherHop,min_comm,max_comm],fun _ => rfl⟩
  obtain ⟨x,_,unique⟩ := L.existsUnique_exterior fixed (headerBits bits fit) high payload
  exact fun ext => ⟨fun h => (unique ext h).trans (unique _ valid).symm,fun h => h ▸ valid⟩

/-- Read and compare the common bit list from the actual processor fields after
startup. No populated routing-table assumption is needed before these instructions. -/
theorem native_copy (L : WireLayout (R+1) r link) (G : Wiring R r t d link inner n Edge)
    (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (bits : List Bool)
    (length : bits.length = L.header) (common : ∀ k, (L.exteriorEquiv ext).broadcast k = headerBits bits length)
    (ibase hbase starbase dst : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hw : 0 < w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (image : (G.transferFrame u L.header dst).At (readings pub) (readings m))
    (fit : (G.transferFrame u L.header dst).Fits w (pub 0).val) :
    let f := G.transferFrame u L.header dst
    BoundedRun pub mac readBroadcast s m f.readTicks (fun z =>
      f.Stable z.reg ∧ z.mem = f.copied (readings m) L.header ∧
      ∀ j : Fin bits.length, z.mem (dst+j.val) = bits[j.val].toNat) := by
  intro f
  have h := f.partner_spec L.three
  let partner : Fin (R+1) := ⟨f.partner,h.2⟩
  have hp : u ≠ partner := fun he => h.1 (congrArg Fin.val he.symm)
  have read (v : Fin (R+1)) (hv : u ≠ v) (i : Fin L.header) :
      readings m (f.addr v i) = (headerBits bits length i).toNat := by
    have got := G.read_message_header L u v hv pin ext ibase hbase starbase m physical hw i
    rw [common] at got
    exact got
  have agree : f.Agrees (readings m) := by
    intro v hv hd j hj
    exact (read ⟨v,hv⟩ (fun he => hd (congrArg Fin.val he.symm)) ⟨j,hj⟩).trans (read partner hp ⟨j,hj⟩).symm
  have source : f.ReferenceBits (readings m) := fun i hi => (read partner hp ⟨i,hi⟩).trans_lt (Bool.toNat_lt _)
  apply ((readBroadcast_test f pub mac s m image fit source).complete agree).mono le_rfl
  rintro z ⟨stable,stored⟩
  refine ⟨stable,stored,?_⟩
  intro j
  have bound : j.val < L.header := length ▸ j.isLt
  change z.mem (f.dst+j.val) = _
  rw [stored,f.copied_at (readings m) (show j.val < f.header from bound)]
  exact read partner hp ⟨j.val,bound⟩

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionJointHeader
section
/-! # The copied public branch, auxiliary and tally fields on the native evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA DiagonalResidueRAM

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- Recover the actual bit words at the destination of the native common-prefix read. -/
theorem flatAt_of_values (hw : 0 < w) (m : Memory w) (dst : ℕ) (bits : List Bool)
    (values : ∀ i : Fin bits.length, readings m (dst+i.val) = bits[i.val].toNat) : FlatAt m dst bits := by
  intro i
  apply Fin.ext
  rw [word_val _ _ ((Bool.toNat_lt _).trans_le (Nat.one_lt_pow hw.ne' (by decide)))]
  exact values i

/-- Starting from the real processor input and a populated scalar frame, the
evaluation header is read from the physical exterior blocks. Its mode, auxiliary
and subtotal fields occupy separate fixed offsets in the native copy. -/
theorem evaluation_copy {h labels : ℕ} (L : WireLayout (R+1) r link) (G : Wiring R r t d link inner n Edge)
    (u : Fin (R+1)) (pin : Fin d → Bool) (aux : List Bool) (b extra : ℕ)
    (claims : Fin (R+1) → Fin (h+labels) → ℕ)
    (length : 1+aux.length+(R+1)*(h+labels)*b+extra = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool)
    (ibase hbase starbase dst : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hw : 0 < w) :
    let bits := padded (evaluation aux b claims) extra
    let fits : bits.length = L.header := by simpa [bits,padded,evaluation_length] using length
    let ext := exterior L bits fits payload
    let f := G.transferFrame u L.header dst
    (G.processorFields u pin ext ibase hbase starbase).ContainsInput m →
    f.At (readings pub) (readings m) → f.Fits w (pub 0).val →
    ∃ es q mq, Runs pub mac readBroadcast s m es q mq ∧ traceCost es ≤ f.readTicks ∧
      readings mq = f.copied (readings m) L.header ∧ FlatAt mq dst bits ∧
      mq dst = word w 1 ∧ FlatAt mq (dst+1) aux ∧
      DiagonalTallyBits.WordsAt mq (dst+1+aux.length) (DiagonalTallyRAM.broadcast b claims) := by
  intro bits fits ext f physical resident room
  obtain ⟨es,q,mq,run,cost,_,mem,vals⟩ := native_copy L G u pin ext bits fits
    (exterior_header L bits fits payload) ibase hbase starbase dst pub mac s m hw physical resident room
  have flat := flatAt_of_values hw mq dst bits vals
  have fields : FlatAt mq dst (spelling aux (DiagonalTallyRAM.broadcast b claims)) := flat.left
  have mode := fields (⟨0,by simp [spelling]⟩)
  have aux' := (FlatAt.right (xs := [true]) (ys := aux++(DiagonalTallyRAM.broadcast b claims).flatten) fields).left
  exact ⟨es,q,mq,run,cost,mem,flat,by simpa [spelling] using mode,aux',fieldsAt_padded hw dst aux _ extra flat⟩

/-- Supply all tally-stage input hypotheses from scalar layout, stored increment
records and a genuine copied evaluation header. The local scatter preserves those
raw words by the disjoint half-open ranges, giving the stage's required `bitsAt`. -/
theorem tally_input {teams h labels b : ℕ} (claims : Fin teams → Fin (h+labels) → ℕ)
    (aux : List Bool) (extra dst : ℕ) (f : DiagonalTallyRAM.Frame)
    (pub : Arg → Word w) (m : Memory w) (rs : List (ℕ × ℕ)) (hw : 0 < w)
    (copy : FlatAt m dst (padded (evaluation aux b claims) extra))
    (rawBase : f.rawBits = dst+1+aux.length) (nTeams : f.teams = teams)
    (nDim : f.dim = h+labels) (width : f.width = b)
    (fit : f.addressesFit w (pub 0).val) (resident : f.resident pub m)
    (records : DiagonalTallyScatter.RecordsAt m f.records rs) (count : rs.length = f.count)
    (coords : ∀ r ∈ rs, r.1 < f.dim)
    (valuesFit : ∀ a, (m a).val + DiagonalTallyScatter.incrementAt f.localBase a rs < 2^w)
    (recordsDisjoint : DiagonalTallyRAM.separated f.records (2*f.count) f.localBase f.dim)
    (localDir : DiagonalTallyRAM.separated f.localBase f.dim ((pub 0).val+32) 12)
    (claimDir : DiagonalTallyRAM.separated f.claims (f.teams*f.dim) ((pub 0).val+32) 12)
    (rawLocal : DiagonalTallyRAM.separated f.localBase f.dim f.rawBits ((f.teams*f.dim)*f.width))
    (rawClaim : DiagonalTallyRAM.separated f.rawBits ((f.teams*f.dim)*f.width) f.claims (f.teams*f.dim))
    (claimLocal : DiagonalTallyRAM.separated f.localBase f.dim f.claims (f.teams*f.dim))
    (claimBeforeTotal : f.claims+f.dim*f.teams ≤ f.totals) :
    DiagonalTallyRAM.Input f pub m rs (DiagonalTallyRAM.broadcast b claims) := by
  apply DiagonalTallyRAM.Input.of_disjoint f pub m rs _ fit resident records count coords valuesFit
    _ _ _ recordsDisjoint localDir claimDir rawLocal rawClaim claimLocal claimBeforeTotal
  · rw [rawBase]
    exact fieldsAt_padded hw dst aux _ extra copy
  · rw [nTeams,nDim]
    exact field_count claims b
  · rw [width]
    exact field_width claims b

/-- The all-zero branch has the same physical header capacity. Its unique exterior
also zeros every transmission and padding bit, and the copied native branch is zero. -/
theorem unit_copy (L : WireLayout (R+1) r link) (G : Wiring R r t d link inner n Edge)
    (u : Fin (R+1)) (pin : Fin d → Bool) (ibase hbase starbase dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (hw : 0 < w) :
    let bits := unit L.header
    let fits : bits.length = L.header := List.length_replicate
    let ext := exterior L bits fits (fun _ _ _ => false)
    let f := G.transferFrame u L.header dst
    (G.processorFields u pin ext ibase hbase starbase).ContainsInput m →
    f.At (readings pub) (readings m) → f.Fits w (pub 0).val →
    ∃ es q mq, Runs pub mac readBroadcast s m es q mq ∧ traceCost es ≤ f.readTicks ∧
      FlatAt mq dst bits ∧ mq dst = word w 0 := by
  intro bits fits ext f physical resident room
  obtain ⟨es,q,mq,run,cost,_,_,vals⟩ := native_copy L G u pin ext bits fits
    (exterior_header L bits fits _) ibase hbase starbase dst pub mac s m hw physical resident room
  have flat := flatAt_of_values hw mq dst bits vals
  have h : 0 < bits.length := fits ▸ room.branch
  exact ⟨es,q,mq,run,cost,flat,by simpa [bits,unit] using flat ⟨0,h⟩⟩

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI
end
