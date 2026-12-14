-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0292x1
import OAI.Fused.B0267
import OAI.Fused.B0285x1
import OAI.Fused.B0234
import OAI.Fused.B0292x0
import OAI.Computability.BorderVNP.DiagonalTallyCellReports

-- SOURCE OAI.Computability.BorderVNP.CellSubtotalInputs
section
/-! # Inputs and compact output lengths of individual reported subtotal rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

/-- The actual native child invoked by the subtotal pass at one indexed report. -/
noncomputable def reportRow :
    Statement (prodCode Typed.directory (prodCode Nat.bits Typed.naturals))
      (fun x => Gadget.row x.1 x.2.1 x.2.2) := by
  let env := Procedure.first Typed.directory (prodCode Nat.bits Typed.naturals)
  let entry := Procedure.second Typed.directory (prodCode Nat.bits Typed.naturals)
  exact gadgetRowStmt ((Procedure.identity Typed.directory).comp env)
    ((Procedure.first Nat.bits Typed.naturals).comp entry) ((Procedure.second Nat.bits Typed.naturals).comp entry)

private theorem piece_length {T : Type} (f : T → List Bool) (xs : List T) (x : T) (hx : x ∈ xs) :
    (f x).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp at hx
  | cons t ts ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp hx with rfl | hm
    · exact Nat.le_add_right ..
    · exact (ih hm).trans (Nat.le_add_left ..)

/-- The serialization of each report row is a contiguous component of the full
private directory serialization. Consequently a size bound on the whole directory
also bounds every true output retained during indexed report compilation. -/
theorem reportRow_output_length (D : Directory) (p : ℕ) (i : Fin D.reportedCounts.length) :
    (serialized 8 (Gadget.row D i D.reportedCounts[i])).length ≤ (serialized 8 (D.program p)).length := by
  have hr : Gadget.row D i D.reportedCounts[i] ∈ D.reportedCounts.zipIdx.map (fun z => Gadget.row D z.2 z.1) :=
    List.mem_map.mpr ⟨(D.reportedCounts[i],i.val),List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt),rfl⟩
  have hs : (serialized 8 (Gadget.row D i D.reportedCounts[i])).length ≤ (serialized 8 D.subtotalGuards).length := by
    rw [Directory.subtotalGuards,serialized_sequence_list]
    exact piece_length _ _ _ hr
  apply hs.trans
  simp only [Directory.program,Directory.checkAssignment,Directory.countGuards,serialized,wire,records_append,List.length_append]
  omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSubtotalEmitCost
section
/-! # Aggregate native clock of the reported subtotal pass

The indexed mapper is charged at the actual list entries. The retained output of
one pass over all boxes is bounded by the compact serialization of the complete
directory, independently of the time spent computing that output. This avoids
squaring the exponent of the inner box scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

private theorem reports_length (D : Directory) : (reportsCode D.reportedCounts).length ≤ (Typed.directory D).length := by
  simp only [Typed.directory,prodCode,pairBits_length,reportsCode]
  omega

private noncomputable def reportSource := getReports.comp (Procedure.identity Typed.directory)

private theorem reportSource_meter (D : Directory) :
    reportSource.meter D ≤ (reportSource.bound.eval 1+3)*((Typed.directory D).length+1) := by
  have h := reportSource.cost_pow D (d := 1) (by unfold reportSource; cqf_degree)
  have hr := reports_length D
  rw [pow_one] at h
  change reportSource.cost D + (Typed.directory D).length + (reportsCode D.reportedCounts).length+1 ≤ _
  rw [Nat.add_mul]; omega

set_option maxHeartbeats 2000000 in
/-- One additional factor of the local load pays for all reported IDs. The input,
output and report-count bounds come from the compact directory. The child meter
is evaluated only on reports that occur, including zero and empty counts. -/
theorem subtotalGuards_meter_of_rows (B e j : ℕ) (he : 18 ≤ e) :
    ∃ K : ℕ, ∀ (D : Directory) (p X L : ℕ), 1 ≤ X → 1 ≤ L →
      D.reportedCounts.length ≤ B*X → (Typed.directory D).length ≤ B*X^2*L^j →
      (serialized 8 (D.program p)).length ≤ B*X^2*L^j →
      (∀ i : Fin D.reportedCounts.length, reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ B*X^e*L^j) →
      (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤ K*X^(e+1)*L^(j*9) := by
  obtain ⟨Q,hQ⟩ := meter_sequenceMapIdx Typed.directory Typed.naturals []
  let A := B+1
  let G := reportSource.bound.eval 1+3
  let C := B+(4*A)^9+(8*A^2)^2+1
  refine ⟨Q*(G*A+A*C),?_⟩
  intro D p X L hX hL hn hd hp hr
  let Y := L^j
  let Z := X^e*Y^9
  let n := D.reportedCounts.length
  let raw := (prodCode Typed.directory reportsCode (D,D.reportedCounts)).length
  let words := B*X^2*Y
  let span := Procedure.tabSpan (prodCode Typed.directory reportsCode) n (D,D.reportedCounts) words
  have hA : 1 ≤ A := Nat.succ_pos _
  have hY : 1 ≤ Y := Nat.one_le_pow j L hL
  have hZ : 1 ≤ Z := Nat.mul_pos (Nat.one_le_pow _ _ hX) (Nat.one_le_pow _ _ hY)
  have hpow (k q : ℕ) (hk : k ≤ e) (hq : q ≤ 9) : X^k*Y^q ≤ Z :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hX hk) (Nat.pow_le_pow_right hY hq)
  have hxy : 1 ≤ X^2*Y := Nat.mul_pos (Nat.one_le_pow _ _ hX) hY
  have hw : words+1 ≤ A*(X^2*Y) := by
    dsimp [words,A]
    rw [Nat.succ_mul,Nat.mul_assoc]
    omega
  have hnm : n+1 ≤ A*X := by
    change D.reportedCounts.length+1 ≤ (B+1)*X
    rw [Nat.succ_mul]; omega
  have hraw : raw+1 ≤ (4*A)*(X^2*Y) := by
    have hv := reports_length D
    change (Typed.directory D).length ≤ words at hd
    simp only [raw,prodCode,pairBits_length]
    rw [Nat.mul_assoc]
    omega
  have hspan : span ≤ (8*A^2)*(X^3*Y) := by
    have hpair := Nat.mul_le_mul hnm hw
    rw [show (A*X)*(A*(X^2*Y)) = A^2*(X^3*Y) by ring] at hpair
    have h₀ : A*(X^2*Y) ≤ A^2*(X^3*Y) := Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
      (Nat.mul_le_mul_right Y (Nat.pow_le_pow_right hX (by decide)))
    have h₁ : A*X ≤ A^2*(X^3*Y) := by
      apply Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
      exact (Nat.le_self_pow (by decide) X).trans (Nat.le_mul_of_pos_right _ hY)
    change raw+n+(n+1)*(words+1)+1 ≤ _
    rw [Nat.mul_assoc] at hraw ⊢
    omega
  have h₀ : B*X^e*Y ≤ B*Z := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by simpa using hpow e 1 le_rfl (by decide))
  have h₁ : (raw+1)^9 ≤ (4*A)^9*Z := by
    apply (Nat.pow_le_pow_left hraw 9).trans
    rw [Nat.mul_pow (4*A) (X^2*Y), Nat.mul_pow (X^2) Y,← Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (hpow 18 9 he le_rfl)
  have h₂ : span^2 ≤ (8*A^2)^2*Z := by
    apply (Nat.pow_le_pow_left hspan 2).trans
    rw [Nat.mul_pow (8*A^2) (X^3*Y),Nat.mul_pow (X^3) Y,← Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (hpow 6 2 (by omega) (by decide))
  have hbody : B*X^e*Y+(raw+1)^9+span^2+1 ≤ C*Z := by
    dsimp [C]; rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul]; omega
  have hout (i : Fin n) : (serialized 8 (Gadget.row D i D.reportedCounts[i])).length ≤ words :=
    (reportRow_output_length D p i).trans hp
  have hchild (i : Fin n) : reportRow.cost (D,i.val,D.reportedCounts[i]) ≤ B*X^e*Y :=
    (Procedure.cost_le_meter _ _).trans (hr i)
  have htotal := hQ (f := Gadget.row) reportSource reportRow D hout hchild
  change (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤
    Q*(reportSource.meter D+(n+1)*(B*X^e*Y+(raw+1)^9+span^2+1)) at htotal
  have hprep := reportSource_meter D
  have hdir : (Typed.directory D).length+1 ≤ A*Z :=
    (Nat.add_le_add_right hd 1).trans (hw.trans (Nat.mul_le_mul_left _ (by simpa using hpow 2 1 (by omega) (by decide))))
  have hprep' := hprep.trans (Nat.mul_le_mul_left G hdir)
  have hpre : G*(A*Z) ≤ G*A*(X*Z) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hX)
  have hrows := Nat.mul_le_mul hnm hbody
  rw [show (A*X)*(C*Z) = A*C*(X*Z) by ring] at hrows
  apply htotal.trans
  have hsum := Nat.add_le_add (hprep'.trans hpre) hrows
  rw [← Nat.add_mul] at hsum
  calc _ ≤ Q*((G*A+A*C)*(X*Z)) := Nat.mul_le_mul_left _ hsum
       _ = _ := by dsimp [Z,Y]; rw [Nat.pow_succ, Nat.pow_mul]; ring

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellBoxSpanWidth
section
/-! # Combined private box span for arbitrary binary identifier widths

Global record IDs may be numerically large. Their contribution to the
source and resolved block tables is through their canonical binary length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The raw numerical maximum enters the block-span estimate only through its binary width. -/
theorem blockSpan_static_width (D : Directory) (p : ℕ) {A M U : ℕ} (hs : D.StaticBounds A M)
    (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U) :
    blockSpan D ≤ (300*(8*A+4)+8*A)*(M+1)^2*(U.size+1) := by
  have hw := words_length_from_static D p hs hstore
  have hd := (typed_directory_length D p h).trans
    (Nat.mul_le_mul_right (U.size+1) (Nat.mul_le_mul_left 300 hw))
  have hm : M+1 ≤ (M+1)^2 := Nat.le_self_pow (by decide) _
  have hb := (resolved_length_le D h).trans
    (Nat.mul_le_mul_right (U.size+1) (Nat.mul_le_mul_left 8 (hs.boxes.trans (Nat.mul_le_mul_left A hm))))
  exact (Nat.add_le_add hd hb).trans_eq (by ring)

/-- An actual degree-`d` clock on box span gives degree `2*d` in local load and
degree `j*d` in any global width scale controlling the scalar fields. -/
theorem meter_width_of_blockSpan {β : Type} {eb : β → List Bool} {f : Directory → β}
    {d : ℕ} {prog : Procedure Typed.directory eb f} (hp : Procedure.Measured blockSpan d prog id)
    (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      prog.meter D ≤ C*(M+1)^(2*d)*L^(j*d) := by
  obtain ⟨K,hK⟩ := hp
  let H := (300*(8*A+4)+8*A)*B
  refine ⟨(K+1)*(H+1)^d,by positivity,?_⟩
  intro D p M U L hL hs hstore h hu
  have hb := (blockSpan_static_width D p hs hstore h).trans (Nat.mul_le_mul_left _ hu)
  let S := (M+1)^2*L^j
  have hS : 0 < S := by dsimp [S]; positivity
  have hspan : blockSpan D+1 ≤ (H+1)*S := by
    have : (300*(8*A+4)+8*A)*(M+1)^2*(B*L^j) = H*S := by dsimp [H,S]; ring
    rw [this] at hb
    rw [Nat.add_mul,Nat.one_mul]; omega
  calc prog.meter D ≤ K*(blockSpan D+1)^d := hK D
       _ ≤ (K+1)*((H+1)*S)^d := Nat.mul_le_mul (Nat.le_succ K) (Nat.pow_le_pow_left hspan d)
       _ = _ := by simp only [S,Nat.mul_pow,← pow_mul,Nat.mul_assoc]

/-- The visit counter works with every width scale that bounds the stored binary IDs. -/
theorem getVisitCount_meter_static_width (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      getVisitCount.meter D ≤ C*(M+1)^60*L^(j*30) :=
  meter_width_of_blockSpan measured_getVisitCount A B j

/-- The resolved-block routine has the same uniform bit-width guarantee. -/
theorem getBlocks_meter_static_width (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      getBlocks.meter D ≤ C*(M+1)^60*L^(j*30) :=
  meter_width_of_blockSpan measured_getBlocks A B j

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLocalSweepWidth
section
/-! # Width of the real scalar fields passed to each compact box visit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

/-- Bounds on the actual binary fields of the three prepared sweep parameters. -/
def ParamsWidth (x : Params) (W : ℕ) : Prop :=
  x.1.size+1 ≤ W ∧ x.2.1.size+1 ≤ W ∧ x.2.2.size+1 ≤ W

/-- Joint maximum of the raw scalar values and the three prepared parameters. -/
def visitMax (U : ℕ) (x : Params) : ℕ := max U (max x.1 (max x.2.1 x.2.2))

/-- The independently prepared parameters and the raw field bound are covered by the joint maximum. -/
theorem visitMax_bounds (U : ℕ) (x : Params) : U ≤ visitMax U x ∧ ParamsBound x (visitMax U x) := by
  unfold visitMax ParamsBound
  omega

/-- Cubing the joint field maximum to cover every cumulative occurrence ordinal
still requires only linearly many binary digits. -/
theorem visitMax_cube_width {U W : ℕ} {x : Params} (hu : U.size+1 ≤ W) (hp : ParamsWidth x W) :
    ((visitMax U x+1)^3).size+1 ≤ 3*W+2 := by
  obtain ⟨h₁,h₂,h₃⟩ := hp
  have hmax : visitMax U x < 2^W := max_lt (Nat.size_le.mp (by omega)) (max_lt
    (Nat.size_le.mp (by omega)) (max_lt (Nat.size_le.mp (by omega)) (Nat.size_le.mp (by omega))))
  have hpow := Nat.size_le_size (Nat.pow_le_pow_left (show visitMax U x+1 ≤ 2^W by omega) 3)
  rw [← pow_mul,Nat.size_pow] at hpow
  omega

/-- The complete source and resolved sweep span only depend on the widths of the
prepared parameters and of the raw fields. -/
theorem sweepSpan_static_width (D : Directory) (p : ℕ) (params : Params) {A M U W : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U)
    (hu : U.size+1 ≤ W) (hp : ParamsWidth params W) :
    sweepSpan (params,D)+1 ≤ (300*(8*A+4)+8*A+8)*(M+1)^2*W := by
  obtain ⟨h₁,h₂,h₃⟩ := hp
  have hP : (paramsCode params).length+1 ≤ 8*W := by
    simp only [paramsCode,ExactQuantumFactoring.BitStackProgram.prodCode,
      ExactQuantumFactoring.BitStackProgram.pairBits_length,Nat.size_eq_bits_len]
    omega
  have hb := (blockSpan_static_width D p hs hstore h).trans (Nat.mul_le_mul_left _ hu)
  have hw : W ≤ (M+1)^2*W := Nat.le_mul_of_pos_left _ (by positivity)
  change (paramsCode params).length+blockSpan D+1 ≤ _
  calc _ ≤ 8*W+(300*(8*A+4)+8*A)*(M+1)^2*W := by omega
       _ ≤ 8*((M+1)^2*W)+(300*(8*A+4)+8*A)*(M+1)^2*W := by gcongr
       _ = _ := by ring

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellReportFieldWidth
section
/-! # Local subtotal word widths in the actual supplied bit layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Finish

open CellMacro.Generator DiagonalTallyCellReports

/-- The binary field for counts up to and including the cap uses exactly its bit length. -/
theorem countWidth_eq (cap : ℕ) : Nat.clog 2 (cap+1) = cap.size := by
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.size_le,Nat.clog_le_iff_le_pow (by decide)]
  omega

/-- If the common count cap is polynomially bounded, each canonical source
report has logarithmic width, independently of how many sites and reports exist. -/
theorem reportWidth_le {base gadgets cap n B j r : ℕ} {bits : List ℕ}
    (hr : 1 ≤ r) (hcap : cap ≤ B*(n+2)^j)
    (h : bits ∈ countFields base gadgets (Nat.clog 2 (cap+1))) :
    bits.length ≤ (B.size+j)*(TeamScales.logWidth r n+1) := by
  rw [countField_length _ _ _ h,countWidth_eq]
  have hc := size_of_polynomial_field hcap
  have hw := size_le_logWidth n r hr
  have hm := Nat.mul_le_mul_left j (Nat.add_le_add_right hw 1)
  have hb : B.size ≤ B.size*(TeamScales.logWidth r n+1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.add_mul]
  omega

/-- For a complete cell whose report bank is the canonical sequence of count
fields, the field bound applies to every actual report passed to the printer. -/
theorem directoryReportWidth_le (D : Directory) {base gadgets cap n B j r : ℕ} (hr : 1 ≤ r)
    (hcap : cap ≤ B*(n+2)^j)
    (layout : D.reportedCounts = countFields base gadgets (Nat.clog 2 (cap+1))) :
    ∀ bits ∈ D.reportedCounts, bits.length ≤ (B.size+j)*(TeamScales.logWidth r n+1) := by
  rw [layout]
  exact fun _ h => reportWidth_le hr hcap h

end CellSparse.Packet.Emit.Finish

end BorderVNP
end Computability
end OAI
end
