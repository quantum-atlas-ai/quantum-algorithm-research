import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRawGeneratedPhase
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawPhase
set_option backward.isDefEq.respectTransparency false
/-! The real unscaled-input phase program is consumed by the original LCHS
raw schedule. Producing that schedule's input fraction and s/p tapes remains
an upstream execution obligation; this interface does not execute it for free. -/
set_option autoImplicit false
set_option maxRecDepth 6000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

private theorem decode (N : ℤ) : binarySignedValue (decide (N<0)) N.natAbs.bits = N := by
  by_cases hn : N < 0
  · simp [binarySignedValue,binary_lsb_value_bits,hn,abs_of_neg hn]
  · simp [binarySignedValue,binary_lsb_value_bits,hn,abs_of_nonneg (le_of_not_gt hn)]

def rawGeneratedPhaseMachineRun (N : ℤ) (D p s : ℕ) : BitStackConfig 2938 36 :=
  bitStackRun binaryRawGeneratedPhaseProgram
    (binaryRawGeneratedPhaseBudget (decide (N<0)) N.natAbs.bits D.bits p.bits s.bits)
    (binaryRawGeneratedPhaseInput (decide (N<0)) N.natAbs.bits D.bits p.bits s.bits)

/-- The original denominator is supplied; its shift, record, scale, rounding
and every repeated square are performed by the same machine run. -/
theorem raw_phase_machine_outputs (N : ℤ) (D p s : ℕ) (hD : 0 < D) :
    let z := integerTaylorRecord N (D*2^s) p
    let y := integerDyadicSquares (2^p) (integerHornerRound (2^p) z) s
    let run := rawGeneratedPhaseMachineRun N D p s
    (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) = y := by
  have h := binary_stack_raw_generated_phase_execution (decide (N<0)) N.natAbs.bits
    D.bits p.bits s.bits (by simpa only [binary_lsb_value_bits] using hD)
  simpa only [rawGeneratedPhaseMachineRun,rawPhaseRecord,rawPhaseValue,decode,
    binary_lsb_value_bits] using
    h.2.2.2.2.2.2.2.1

/-- Exact rational algorithm semantics for all positive, possibly unreduced
source denominators and arbitrary supplied original scale/precision. -/
theorem raw_phase_machine_value (N : ℤ) (D p s : ℕ) (hD : 0 < D) :
    let run := rawGeneratedPhaseMachineRun N D p s
    integerDyadicValue p (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) =
      rationalPhaseApprox ((N : ℚ)/(D : ℚ)) s p := by
  dsimp only
  rw [raw_phase_machine_outputs N D p s hD,integer_dyadic_squares_eq,integer_taylor_record_eq,
    integer_taylor_eq N (D*2^s) p (Nat.mul_pos hD (by positivity))]
  simp only [rationalPhaseApprox,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_mul_eq_div_div]

/-- The original LCHS schedule now feeds a real unscaled-fraction phase
backend, rather than a mathematical Horner/iterate expression alone.
This does not claim the upstream raw schedule has already been compiled. -/
theorem raw_lchs_phase_backend_value (A Ω T E Z : BinaryRationalInput) :
    let r := (computedRawSchedule A Ω T E Z).value
    let run := rawGeneratedPhaseMachineRun r.phaseArgument.num r.phaseArgument.den.natAbs
      r.phasePrecision r.phaseScale
    integerDyadicValue r.phasePrecision
      (binarySignedTapeValue (run.tapes 6),binarySignedTapeValue (run.tapes 7)) =
      rationalGeneratedPhase A.value Ω.value T.value E.value := by
  have h := raw_generated_phase_prefix_and_final A Ω T E Z
  dsimp only at h ⊢
  let r := (computedRawSchedule A Ω T E Z).value
  have hd : 0 < r.phaseArgument.den.natAbs := Int.natAbs_pos.mpr h.1.ne'
  rw [raw_phase_machine_outputs _ _ _ _ hd]
  exact h.2.2

end QuantumAlgorithmResearch.LCHSCommutatorScaling
