import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPhaseCoefficientModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRawPhaseCost
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackIntegerCoefficient
set_option backward.isDefEq.respectTransparency false
/-! The actual phase tapes feed the actual integer table through paid sequential
composition. Six other fields are input tapes at this boundary. They are not
produced for free, and no already-generated phase is supplied to the machine. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

attribute [local instance] phaseCoefficientStacks_neZero

private theorem decode (N : ℤ) : binarySignedValue (decide (N<0)) N.natAbs.bits = N := by
  by_cases hn : N<0
  · simp [binarySignedValue,binary_lsb_value_bits,hn,abs_of_neg hn]
  · simp [binarySignedValue,binary_lsb_value_bits,hn,abs_of_nonneg (le_of_not_gt hn)]
private theorem tape_decode (N : ℤ) : binarySignedTapeValue (decide (N<0)::N.natAbs.bits) = N := by
  exact decode N

private theorem table_value (y : ℤ × ℤ) (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) :
    coefficientRawValues (phaseCoefficientSourceSigns y fn) (phaseCoefficientSourceMagnitudes y fs) =
      phaseCoefficientTable y fn fs := by
  simp [coefficientRawValues,phaseCoefficientSourceSigns,phaseCoefficientSourceMagnitudes,
    phaseCoefficientTable,decode]

private theorem coefficient_run (nn : Fin 8 → Bool) (xs : Fin 8 → List Bool) :
    bitStackRun binaryIntegerCoefficientProgram (binaryIntegerCoefficientBudget xs)
      (binaryIntegerCoefficientInput nn xs) = binaryIntegerCoefficientOutput nn xs (coefficientRawValues nn xs) := by
  have full := binary_stack_integer_coefficient_execution.1
  unfold BinaryIntegerCoefficientContract at full
  have h := full nn xs
  dsimp only at h
  with_reducible exact h.1

private theorem frame_left (v : Fin 36 → List Bool) (f : Fin 42 → List Bool) :
    framedTapes phaseCoefficientLeftPorts v f = ![v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28,v 29,v 30,v 31,v 32,v 33,v 34,v 35,f 36,f 37,f 38,f 39,f 40,f 41] := by
  funext i; fin_cases i
  · exact framed_at phaseCoefficientLeftPorts v f 0
  · exact framed_at phaseCoefficientLeftPorts v f 1
  · exact framed_at phaseCoefficientLeftPorts v f 2
  · exact framed_at phaseCoefficientLeftPorts v f 3
  · exact framed_at phaseCoefficientLeftPorts v f 4
  · exact framed_at phaseCoefficientLeftPorts v f 5
  · exact framed_at phaseCoefficientLeftPorts v f 6
  · exact framed_at phaseCoefficientLeftPorts v f 7
  · exact framed_at phaseCoefficientLeftPorts v f 8
  · exact framed_at phaseCoefficientLeftPorts v f 9
  · exact framed_at phaseCoefficientLeftPorts v f 10
  · exact framed_at phaseCoefficientLeftPorts v f 11
  · exact framed_at phaseCoefficientLeftPorts v f 12
  · exact framed_at phaseCoefficientLeftPorts v f 13
  · exact framed_at phaseCoefficientLeftPorts v f 14
  · exact framed_at phaseCoefficientLeftPorts v f 15
  · exact framed_at phaseCoefficientLeftPorts v f 16
  · exact framed_at phaseCoefficientLeftPorts v f 17
  · exact framed_at phaseCoefficientLeftPorts v f 18
  · exact framed_at phaseCoefficientLeftPorts v f 19
  · exact framed_at phaseCoefficientLeftPorts v f 20
  · exact framed_at phaseCoefficientLeftPorts v f 21
  · exact framed_at phaseCoefficientLeftPorts v f 22
  · exact framed_at phaseCoefficientLeftPorts v f 23
  · exact framed_at phaseCoefficientLeftPorts v f 24
  · exact framed_at phaseCoefficientLeftPorts v f 25
  · exact framed_at phaseCoefficientLeftPorts v f 26
  · exact framed_at phaseCoefficientLeftPorts v f 27
  · exact framed_at phaseCoefficientLeftPorts v f 28
  · exact framed_at phaseCoefficientLeftPorts v f 29
  · exact framed_at phaseCoefficientLeftPorts v f 30
  · exact framed_at phaseCoefficientLeftPorts v f 31
  · exact framed_at phaseCoefficientLeftPorts v f 32
  · exact framed_at phaseCoefficientLeftPorts v f 33
  · exact framed_at phaseCoefficientLeftPorts v f 34
  · exact framed_at phaseCoefficientLeftPorts v f 35
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide

private theorem frame_right (v : Fin 23 → List Bool) (f : Fin 42 → List Bool) :
    framedTapes phaseCoefficientRightPorts v f = ![f 0,f 1,f 2,f 3,f 4,f 5,v 0,v 1,f 8,f 9,f 10,f 11,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,f 27,f 28,f 29,f 30,f 31,f 32,f 33,f 34,f 35,v 2,v 3,v 4,v 5,v 6,v 7] := by
  funext i; fin_cases i
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · exact framed_at phaseCoefficientRightPorts v f 0
  · exact framed_at phaseCoefficientRightPorts v f 1
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · exact framed_at phaseCoefficientRightPorts v f 8
  · exact framed_at phaseCoefficientRightPorts v f 9
  · exact framed_at phaseCoefficientRightPorts v f 10
  · exact framed_at phaseCoefficientRightPorts v f 11
  · exact framed_at phaseCoefficientRightPorts v f 12
  · exact framed_at phaseCoefficientRightPorts v f 13
  · exact framed_at phaseCoefficientRightPorts v f 14
  · exact framed_at phaseCoefficientRightPorts v f 15
  · exact framed_at phaseCoefficientRightPorts v f 16
  · exact framed_at phaseCoefficientRightPorts v f 17
  · exact framed_at phaseCoefficientRightPorts v f 18
  · exact framed_at phaseCoefficientRightPorts v f 19
  · exact framed_at phaseCoefficientRightPorts v f 20
  · exact framed_at phaseCoefficientRightPorts v f 21
  · exact framed_at phaseCoefficientRightPorts v f 22
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · exact framed_at phaseCoefficientRightPorts v f 2
  · exact framed_at phaseCoefficientRightPorts v f 3
  · exact framed_at phaseCoefficientRightPorts v f 4
  · exact framed_at phaseCoefficientRightPorts v f 5
  · exact framed_at phaseCoefficientRightPorts v f 6
  · exact framed_at phaseCoefficientRightPorts v f 7

private def middle (nn : Bool) (ns ds ps ks : List Bool) (fn : Fin 6 → Bool)
    (fs : Fin 6 → List Bool) (z : IntegerHornerRecord) (y : ℤ × ℤ) : Fin 42 → List Bool :=
  ![nn::ns,ds,ps,ks,denominatorScaleTape ds ks,[],decide (y.1<0)::y.1.natAbs.bits,decide (y.2<0)::y.2.natAbs.bits,[],decide (z.re<0)::z.re.natAbs.bits,decide (z.im<0)::z.im.natAbs.bits,z.den.bits,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],fn 0::fs 0,fn 1::fs 1,fn 2::fs 2,fn 3::fs 3,fn 4::fs 4,fn 5::fs 5]

private theorem combined (nn : Bool) (ns ds ps ks : List Bool) (fn : Fin 6 → Bool)
    (fs : Fin 6 → List Bool) (hD : 0 < binaryLSBValue ds) :
    let z := rawPhaseRecord nn ns ds ps ks
    let y := rawPhaseValue nn ns ds ps ks
    let c := phaseCoefficientTable y fn fs
    let fuel := binaryPhaseCoefficientBudget nn ns ds ps ks fs
    let input := binaryPhaseCoefficientInput nn ns ds ps ks fn fs
    let final := binaryPhaseCoefficientOutput nn ns ds ps ks fn fs z y c
    bitStackRun binaryPhaseCoefficientProgram fuel input = final ∧
    binaryPhaseCoefficientProgram final.pc = .halt ∧
    (∀ extra, bitStackRun binaryPhaseCoefficientProgram (fuel+extra) input = final) ∧
    (∀ j, (bitStackRun binaryPhaseCoefficientProgram j input).tapes 42 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryPhaseCoefficientProgram j input) ≤
      bitStackStoredBits input+j) := by
  dsimp only
  let z := rawPhaseRecord nn ns ds ps ks
  let y := rawPhaseValue nn ns ds ps ks
  let c := phaseCoefficientTable y fn fs
  let f := phaseCoefficientInputFrame nn ns ds ps ks fn fs
  let m := binaryRawGeneratedPhaseBudget nn ns ds ps ks
  let n := binaryIntegerCoefficientBudget (phaseCoefficientSourceMagnitudes y fs)
  let xL : BitStackConfig 2938 36 := ⟨0,fun i => f (phaseCoefficientLeftPorts i)⟩
  have hLI : xL = binaryRawGeneratedPhaseInput nn ns ds ps ks := by
    unfold xL f phaseCoefficientInputFrame binaryRawGeneratedPhaseInput seqInput rawPhaseFrame
    congr 1
    funext i; fin_cases i <;> rfl
  have hL : bitStackRun binaryRawGeneratedPhaseProgram m xL =
      binaryRawGeneratedPhaseOutput nn ns ds ps ks z y := by
    rw [hLI]
    exact (binary_stack_raw_generated_phase_execution nn ns ds ps ks hD).1
  let mid := framedTapes phaseCoefficientLeftPorts (bitStackRun binaryRawGeneratedPhaseProgram m xL).tapes f
  have hM : mid = middle nn ns ds ps ks fn fs z y := by
    dsimp only [mid]
    rw [hL,frame_left]
    rfl
  let xR : BitStackConfig 1622 23 := ⟨0,fun i => mid (phaseCoefficientRightPorts i)⟩
  have hRI : xR = binaryIntegerCoefficientInput (phaseCoefficientSourceSigns y fn)
      (phaseCoefficientSourceMagnitudes y fs) := by
    dsimp only [xR]
    rw [hM]
    congr 1
    funext i; fin_cases i <;> rfl
  have hR : bitStackRun binaryIntegerCoefficientProgram n xR =
      binaryIntegerCoefficientOutput (phaseCoefficientSourceSigns y fn)
        (phaseCoefficientSourceMagnitudes y fs) c := by
    rw [hRI]
    have h := coefficient_run (phaseCoefficientSourceSigns y fn) (phaseCoefficientSourceMagnitudes y fs)
    rw [table_value] at h
    exact h
  have hs := sequential_execution 2938 1622 36 23 42 binaryRawGeneratedPhaseProgram
    binaryIntegerCoefficientProgram phaseCoefficientLeftPorts phaseCoefficientRightPorts 0 0 f m n
    (by change binaryRawGeneratedPhaseProgram (bitStackRun binaryRawGeneratedPhaseProgram m xL).pc = .halt
        rw [hL]; rfl)
    (by change binaryIntegerCoefficientProgram (bitStackRun binaryIntegerCoefficientProgram n xR).pc = .halt
        rw [hR]; rfl)
  dsimp only at hs
  let final : BitStackConfig 4560 43 :=
    ⟨Fin.natAdd 2938 (bitStackRun binaryIntegerCoefficientProgram n xR).pc,
      Fin.snoc (framedTapes phaseCoefficientRightPorts (bitStackRun binaryIntegerCoefficientProgram n xR).tapes mid) []⟩
  have hf : final = binaryPhaseCoefficientOutput nn ns ds ps ks fn fs z y c := by
    dsimp only [final]
    rw [hR,hM,frame_right]
    rfl
  have hp : seqProgram binaryRawGeneratedPhaseProgram binaryIntegerCoefficientProgram
      phaseCoefficientLeftPorts phaseCoefficientRightPorts 0 = binaryPhaseCoefficientProgram := rfl
  have hi : seqInput (q:=1622) 0 f = binaryPhaseCoefficientInput nn ns ds ps ks fn fs := rfl
  rw [hp,hi] at hs
  have hlast : Fin.last 42 = (42 : Fin 43) := rfl
  rw [hlast] at hs
  with_reducible
    change bitStackRun binaryPhaseCoefficientProgram (m+1+n) (binaryPhaseCoefficientInput nn ns ds ps ks fn fs) = final ∧
      binaryPhaseCoefficientProgram final.pc = .halt ∧
      (∀ extra, bitStackRun binaryPhaseCoefficientProgram (m+1+n+extra)
        (binaryPhaseCoefficientInput nn ns ds ps ks fn fs) = final) ∧
      (∀ j, (bitStackRun binaryPhaseCoefficientProgram j (binaryPhaseCoefficientInput nn ns ds ps ks fn fs)).tapes 42 = []) ∧
      (∀ j, j ≤ m+1+n → bitStackStoredBits
        (bitStackRun binaryPhaseCoefficientProgram j (binaryPhaseCoefficientInput nn ns ds ps ks fn fs)) ≤
        bitStackStoredBits (binaryPhaseCoefficientInput nn ns ds ps ks fn fs)+j) at hs
  rw [hf] at hs
  dsimp only [binaryPhaseCoefficientBudget,z,y,c]
  with_reducible exact hs


/-- Complete same-program execution: the actual phase sources are retained
while the actual integer table is produced. -/
theorem phase_coefficient_machine_execution : BinaryPhaseCoefficientContract := by
  intro nn ns ds ps ks fn fs hD
  dsimp only
  let z := rawPhaseRecord nn ns ds ps ks
  let y := rawPhaseValue nn ns ds ps ks
  let c := phaseCoefficientTable y fn fs
  have h := combined nn ns ds ps ks fn fs hD
  dsimp only at h
  refine ⟨h.1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.1]; rfl
  · rw [h.1]; rfl
  · rw [h.1]; rfl
  · rw [h.1]; rfl
  · rw [h.1]; rfl
  · rw [h.1]
    intro i; fin_cases i <;> rfl
  · rw [h.1]
    exact Prod.ext (tape_decode _) (tape_decode _)
  · rw [h.1]
    exact Prod.ext (tape_decode _) (Prod.ext (tape_decode _) (tape_decode _))
  · rw [h.1]; rfl
  · rw [h.1]; rfl
  · rw [h.1]; rfl
  · rw [h.1]
    change (decide (c.1<0)::c.1.natAbs.bits).length = 1+c.1.natAbs.size
    simp only [List.length_cons,Nat.size_eq_bits_len,Nat.add_comm]
  · rw [h.1]
    change (decide (c.2.1<0)::c.2.1.natAbs.bits).length = 1+c.2.1.natAbs.size
    simp only [List.length_cons,Nat.size_eq_bits_len,Nat.add_comm]
  · rw [h.1]
    change (decide (c.2.2<0)::c.2.2.natAbs.bits).length = 1+c.2.2.natAbs.size
    simp only [List.length_cons,Nat.size_eq_bits_len,Nat.add_comm]
  · rw [h.1]
    intro i h0 h1 h2 h3 h4 h6 h7 h9 h10 h11 h17 h18 h19 hfields
    fin_cases i <;> simp_all [Fin.forall_fin_succ,binaryPhaseCoefficientOutput,
      phaseCoefficientOutputFrame]
  · rw [h.1]; exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · intro j hj
    have hh := h.2.2.2.2 j hj
    have hi : bitStackStoredBits (binaryPhaseCoefficientInput nn ns ds ps ks fn fs) =
        ns.length+ds.length+ps.length+ks.length+phaseCoefficientFieldWidth fs+7 := by
      simp [bitStackStoredBits,binaryPhaseCoefficientInput,seqInput,phaseCoefficientInputFrame,
        phaseCoefficientFieldWidth,Fin.sum_univ_succ]
      omega
    rw [hi] at hh
    omega

private theorem magnitude_width (y : ℤ × ℤ) (fs : Fin 6 → List Bool) :
    coefficientMagnitudeWidth (phaseCoefficientSourceMagnitudes y fs) =
      y.1.natAbs.size+y.2.natAbs.size+phaseCoefficientFieldWidth fs := by
  simp [coefficientMagnitudeWidth,phaseCoefficientSourceMagnitudes,phaseCoefficientFieldWidth,
    Fin.sum_univ_succ,Nat.size_eq_bits_len,Nat.add_assoc]

/-- Total source-only cost/error of the real composed program. It contains
both producers, one paid transfer and all control/cleanup; no phase-width
oracle or separately initialized table run is assumed. -/
theorem phase_coefficient_machine_source_cost : PhaseCoefficientSourceCostContract := by
  intro nn ns ds ps ks fn fs h hD hscale hp
  dsimp only
  let p := binaryLSBValue ps
  let s := binaryLSBValue ks
  let y := rawPhaseValue nn ns ds ps ks
  have hprec : p = 2*s+2+h := hp
  have hw : y.1.natAbs.size ≤ p+2 ∧ y.2.natAbs.size ≤ p+2 := by
    have hh := raw_phase_scheduled_prefix_width (binarySignedValue nn ns)
      (binaryLSBValue ds) s h s hD hscale le_rfl
    dsimp only at hh
    simpa only [y,rawPhaseValue,rawPhaseRecord,← hprec] using hh
  have hm : coefficientMagnitudeWidth (phaseCoefficientSourceMagnitudes y fs)+1 ≤
      2*p+phaseCoefficientFieldWidth fs+5 := by
    rw [magnitude_width]
    omega
  have hpow : (coefficientMagnitudeWidth (phaseCoefficientSourceMagnitudes y fs)+1)^2 ≤
      (2*p+phaseCoefficientFieldWidth fs+5)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul hm hm
  have hr : binaryIntegerCoefficientBudget (phaseCoefficientSourceMagnitudes y fs) ≤
      8192*(2*p+phaseCoefficientFieldWidth fs+5)^2 := by
    exact Nat.mul_le_mul_left 8192 hpow
  have hleft := binary_raw_phase_source_cost nn ns ds ps ks h hD hscale hp
  dsimp only at hleft
  constructor
  · change binaryRawGeneratedPhaseBudget nn ns ds ps ks+1+
      binaryIntegerCoefficientBudget (phaseCoefficientSourceMagnitudes y fs) ≤ _
    exact Nat.add_le_add (Nat.add_le_add_right hleft.1 1) hr
  · have ho := phase_coefficient_machine_execution nn ns ds ps ks fn fs hD
    dsimp only at ho
    rw [ho.2.2.2.2.2.2.2.1]
    have he := hleft.2
    have hl := binary_stack_raw_generated_phase_execution nn ns ds ps ks hD
    dsimp only at hl
    rw [hl.2.2.2.2.2.2.2.1] at he
    exact he

private theorem output_values (nn : Bool) (ns ds ps ks : List Bool)
    (fn : Fin 6 → Bool) (fs : Fin 6 → List Bool) (hD : 0 < binaryLSBValue ds) :
    let run := bitStackRun binaryPhaseCoefficientProgram
      (binaryPhaseCoefficientBudget nn ns ds ps ks fs)
      (binaryPhaseCoefficientInput nn ns ds ps ks fn fs)
    (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) =
      rawPhaseValue nn ns ds ps ks ∧
    (binarySignedTapeValue (run.tapes 17),binarySignedTapeValue (run.tapes 18),
      binarySignedTapeValue (run.tapes 19)) = phaseCoefficientTable (rawPhaseValue nn ns ds ps ks) fn fs := by
  have full := phase_coefficient_machine_execution
  unfold BinaryPhaseCoefficientContract at full
  have ho := full nn ns ds ps ks fn fs hD
  dsimp only at ho ⊢
  with_reducible exact ⟨ho.2.2.2.2.2.2.2.1,ho.2.2.2.2.2.2.2.2.1⟩

/-- Actual combined output from canonical encodings of all supplied integer
fields; parameter production and representation conversion remain upstream. -/
theorem phase_coefficient_machine_outputs : PhaseCoefficientAllIntConsumer := by
  intro N D p s v hD nn ns fn fs z y run
  have ho := output_values nn ns D.bits p.bits s.bits fn fs
    (by simpa only [binary_lsb_value_bits] using hD)
  dsimp (config := {proj := false}) only at ho
  have hactual : bitStackRun binaryPhaseCoefficientProgram
      (binaryPhaseCoefficientBudget nn ns D.bits p.bits s.bits fs)
      (binaryPhaseCoefficientInput nn ns D.bits p.bits s.bits fn fs) = run := rfl
  rw [hactual] at ho
  have hy : rawPhaseValue nn ns D.bits p.bits s.bits = y := by
    simp only [rawPhaseValue,rawPhaseRecord,nn,ns,z,y,decode,binary_lsb_value_bits]
  rw [hy] at ho
  exact ⟨ho.1,ho.2.trans (by simp only [phaseCoefficientTable,fn,fs,decode])⟩

/-- G87: full real phase-to-table execution, the complete source-only
scheduled budget/error and the all-integer consumer. -/
theorem binary_stack_phase_coefficient_execution : PhaseCoefficientPackage :=
  ⟨phase_coefficient_machine_execution,phase_coefficient_machine_source_cost,phase_coefficient_machine_outputs⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
