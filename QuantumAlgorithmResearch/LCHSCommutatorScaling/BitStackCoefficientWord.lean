import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCoefficientWordModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPhaseCoefficient
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRawGeneratedPhaseConsumers
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalScaling
import QuantumAlgorithmResearch.LCHSCommutatorScaling.Frequency
set_option backward.isDefEq.respectTransparency false
/-! Read the actual integer table through positive common scaling. The finite
word, both resource counters and its entire state action agree with the same
already approximated phase. No schedule or rotation-table production is free. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open QuantumAlgorithmResearch.DenseHistory

private theorem actual_outputs (N : ℤ) (D k s : ℕ) (v : Fin 6 → ℤ) (hD : 0 < D) :
    let z := integerTaylorRecord N (D*2^s) k
    let y := integerDyadicSquares (2^k) (integerHornerRound (2^k) z) s
    let run := phaseCoefficientMachineRun N D k s v
    (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) = y ∧
    (binarySignedTapeValue (run.tapes 17),binarySignedTapeValue (run.tapes 18),
      binarySignedTapeValue (run.tapes 19)) =
        integerCoefficientTuple y.1 y.2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  have h := phase_coefficient_machine_outputs N D k s v hD
  dsimp only at h ⊢
  unfold phaseCoefficientMachineRun
  with_reducible exact h

/-- The same actual phase readout agrees with the unscaled rational algorithm. -/
theorem phase_coefficient_machine_phase_value (N : ℤ) (D k s : ℕ) (v : Fin 6 → ℤ)
    (hD : 0 < D) :
    phaseCoefficientReadPhase k (phaseCoefficientMachineRun N D k s v) =
      rationalPhaseApprox ((N : ℚ)/(D : ℚ)) s k := by
  have h := actual_outputs N D k s v hD
  have hp := raw_phase_machine_outputs N D k s hD
  have hv := raw_phase_machine_value N D k s hD
  dsimp only at h hp hv
  unfold phaseCoefficientReadPhase
  rw [h.1]
  rw [hp] at hv
  exact hv

/-- An exact positive factor relates the actual integer output and the
reference coefficients formed from this very run's phase. -/
theorem phase_coefficient_machine_table_scale (N : ℤ) (D k s : ℕ) (v : Fin 6 → ℤ)
    (hD : 0 < D) (hDa : 0 < v 1) (hDw : 0 < v 3) (hV : 0 < v 4) (hDv : 0 < v 5) :
    let run := phaseCoefficientMachineRun N D k s v
    let c := phaseCoefficientReadTable run
    let d := phaseCoefficientReference (phaseCoefficientReadPhase k run) v
    let u := phaseCoefficientCommonScale k v
    0 < u ∧ c = (u*d.1,u*d.2.1,u*d.2.2) := by
  have h := actual_outputs N D k s v hD
  dsimp only at h ⊢
  have hDaQ : (v 1 : ℚ) ≠ 0 := by exact_mod_cast hDa.ne'
  have hDwQ : (v 3 : ℚ) ≠ 0 := by exact_mod_cast hDw.ne'
  have hVQ : (v 4 : ℚ) ≠ 0 := by exact_mod_cast hV.ne'
  have hDvQ : (v 5 : ℚ) ≠ 0 := by exact_mod_cast hDv.ne'
  have hF : (2 : ℚ)^k ≠ 0 := by positivity
  constructor
  · unfold phaseCoefficientCommonScale
    exact mul_pos (mul_pos (mul_pos (by positivity) (by exact_mod_cast hDa))
      (by exact_mod_cast hDw)) (by exact_mod_cast hV)
  · unfold phaseCoefficientReadTable phaseCoefficientReference phaseCoefficientReadPhase
    rw [h.1]
    have hc := congrArg (fun t : ℤ × ℤ × ℤ => ((t.1 : ℚ),(t.2.1 : ℚ),(t.2.2 : ℚ))) h.2
    dsimp only at hc
    rw [hc]
    simp only [integerCoefficientTuple,integerDyadicValue,phaseCoefficientCommonScale,Int.cast_mul]
    apply Prod.ext
    · dsimp only
      field_simp [hF,hDaQ,hDwQ,hVQ,hDvQ]
    · apply Prod.ext <;> dsimp only <;> field_simp [hF,hDaQ,hDwQ,hVQ,hDvQ]

/-- G88, generic actual finite-word consumer. -/
theorem phase_coefficient_machine_word : PhaseCoefficientWordContract := by
  intro N D k s v hD hDa hDw hV hDv
  have h := phase_coefficient_machine_table_scale N D k s v hD hDa hDw hV hDv
  dsimp only at h ⊢
  refine ⟨h.1,h.2,?_⟩
  intro n P Q b i₀ r
  rw [h.2]
  exact local_physical_word_positive_scale n P Q _ _ _ _ b i₀ r h.1

/-- G88, original inputs discharge every positive-scaling premise. -/
theorem raw_lchs_phase_coefficient_word : RawLchsCoefficientWordContract := by
  intro A Ω T E Z ha haω
  dsimp only
  generalize hr : (computedRawSchedule A Ω T E Z).value = r
  have hsem := raw_generated_schedule_semantics A Ω T E Z
  dsimp only at hsem
  rw [hr] at hsem
  obtain ⟨hvalid,_,_,_,_,_,hfreq,harg,hs,hp,_⟩ := hsem
  have hd : 0 < r.phaseArgument.den :=
    hvalid r.phaseArgument (by simp [RawGeneratedSchedule.fractions])
  have hden : 0 < r.frequency.den :=
    hvalid r.frequency (by simp [RawGeneratedSchedule.fractions])
  have hD : 0 < r.phaseArgument.den.natAbs := Int.natAbs_pos.mpr hd.ne'
  have hDq : (r.phaseArgument.den.natAbs : ℚ) = (r.phaseArgument.den : ℚ) := by
    have hh := congrArg (fun z : ℤ => (z : ℚ))
      (show (r.phaseArgument.den.natAbs : ℤ) = r.phaseArgument.den by
        rw [Int.natCast_natAbs,abs_of_pos hd])
    simpa only [Int.cast_natCast] using hh
  have hf := rational_frequency_actual_bounds_and_precision A.value Ω.value ha haω
  dsimp only at hf
  have hν := hf.2.2.2.1
  have hu := (hf.2.2.2.2.2.2.1
    (rationalCoefficientFrequencyBits A.value Ω.value T.value E.value)).1
  have hfreqpos : 0 < rationalCoefficientFrequency A.value Ω.value T.value E.value := by
    have hh : (0 : ℝ) < (rationalCoefficientFrequency A.value Ω.value T.value E.value : ℝ) :=
      hν.trans_le hu
    exact_mod_cast hh
  have hnum : 0 < r.frequency.num := by
    have hv : 0 < r.frequency.value := by rw [hfreq]; exact hfreqpos
    have hdenQ : (0 : ℚ) < (r.frequency.den : ℚ) := by exact_mod_cast hden
    have hnQ : (0 : ℚ) < (r.frequency.num : ℚ) := by
      have hh := (lt_div_iff₀ hdenQ).mp hv
      simpa only [zero_mul] using hh
    exact_mod_cast hnQ
  let v := rawScheduleCoefficientFields A Ω r
  have hDa : 0 < v 1 := by
    change (0 : ℤ) < (A.denominator : ℤ)
    exact PosNum.cast_pos _
  have hDw : 0 < v 3 := by
    change (0 : ℤ) < (Ω.denominator : ℤ)
    exact PosNum.cast_pos _
  have hV : 0 < v 4 := hnum
  have hDv : 0 < v 5 := hden
  have hvalue : rationalPhaseApprox
      ((r.phaseArgument.num : ℚ)/(r.phaseArgument.den.natAbs : ℚ))
      r.phaseScale r.phasePrecision = rationalGeneratedPhase A.value Ω.value T.value E.value := by
    rw [hDq]
    change rationalPhaseApprox r.phaseArgument.value r.phaseScale r.phasePrecision = _
    rw [harg,hs,hp]
    rfl
  have hphase := (phase_coefficient_machine_phase_value r.phaseArgument.num
    r.phaseArgument.den.natAbs r.phasePrecision r.phaseScale v hD).trans hvalue
  have href : phaseCoefficientReference
      (phaseCoefficientReadPhase r.phasePrecision
        (phaseCoefficientMachineRun r.phaseArgument.num r.phaseArgument.den.natAbs
          r.phasePrecision r.phaseScale v)) v =
      rationalGeneratedCoefficients A.value Ω.value T.value E.value := by
    rw [hphase]
    have hA : ((A.numerator : ℤ) : ℚ)/((A.denominator : ℤ) : ℚ) = A.value := by
      simp [BinaryRationalInput.value,ZNum.cast_to_int,PosNum.cast_to_int]
    have hΩ : ((Ω.numerator : ℤ) : ℚ)/((Ω.denominator : ℤ) : ℚ) = Ω.value := by
      simp [BinaryRationalInput.value,ZNum.cast_to_int,PosNum.cast_to_int]
    change (_,(((Ω.numerator : ℤ) : ℚ)/((Ω.denominator : ℤ) : ℚ))*_/
      ((r.frequency.num : ℚ)/(r.frequency.den : ℚ)),
      (((A.numerator : ℤ) : ℚ)/((A.denominator : ℤ) : ℚ))*_/
      ((r.frequency.num : ℚ)/(r.frequency.den : ℚ))) = _
    rw [hA,hΩ]
    change (_,Ω.value*_/r.frequency.value,A.value*_/r.frequency.value) = _
    rw [hfreq]
    rfl
  have hg := phase_coefficient_machine_word r.phaseArgument.num r.phaseArgument.den.natAbs
    r.phasePrecision r.phaseScale v hD hDa hDw hV hDv
  dsimp only at hg
  rw [href] at hg
  with_reducible exact ⟨hphase,hg⟩

/-- Complete G88 package, including automatic original input domain discharge. -/
theorem binary_stack_phase_coefficient_word : PhaseCoefficientWordPackage :=
  ⟨phase_coefficient_machine_word,raw_lchs_phase_coefficient_word⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
