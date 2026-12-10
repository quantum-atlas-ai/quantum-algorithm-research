import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPhaseParameters
import QuantumAlgorithmResearch.DenseHistory.IntegerRoundedPhase
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Actual selection from source rational encodings and a binary error exponent.
The returned k/p and Taylor denominator are physical outputs. Downstream error
formulas show their adequacy, not that this machine has already generated the
Taylor record or run the subsequent phase/quantum algorithm. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

def phaseParametersMachineRun (N : ℤ) (D R : ℕ) : BitStackConfig 121 11 :=
  bitStackRun binaryPhaseParametersProgram
    (binaryPhaseParametersBudget N.natAbs.bits D.bits R.bits)
    (binaryPhaseParametersInput (decide (N<0)) N.natAbs.bits D.bits R.bits)

/-- Parameter outputs of the actual run from original numerator/denominator. -/
theorem phase_parameters_machine_outputs (N : ℤ) (D R : ℕ) (hD : 0 < D) :
    let k := N.natAbs.size+1
    let p := 2*(k+1)+R
    let run := phaseParametersMachineRun N D R
    run.tapes 3 = k.bits ∧ run.tapes 4 = p.bits ∧ run.tapes 5 = (D*2^k).bits := by
  exact (binary_stack_phase_parameters_execution.2 N D R hD).2

/-- The generated denominator and precision satisfy the real Horner and error
preconditions, also for non-reduced source fractions. No GCD is computed. -/
theorem phase_parameters_machine_validity (N : ℤ) (D R : ℕ) (hD : 0 < D) :
    let run := phaseParametersMachineRun N D R
    let k := binaryLSBValue (run.tapes 3)
    let p := binaryLSBValue (run.tapes 4)
    let scaledD := binaryLSBValue (run.tapes 5)
    0 < scaledD ∧ 2*N.natAbs ≤ scaledD ∧ 0 < p ∧
      (4 : ℚ)^(k+1)/(2 : ℚ)^p = 1/(2 : ℚ)^R := by
  obtain ⟨hk,hp,hd⟩ := phase_parameters_machine_outputs N D R hD
  dsimp only at hk hp hd ⊢
  rw [hk,hp,hd]
  simp only [binary_lsb_value_bits]
  refine ⟨by positivity,?_,by omega,?_⟩
  · have hsize := Nat.lt_size_self N.natAbs
    have ha : 2*N.natAbs ≤ 2^(N.natAbs.size+1) := by
      rw [pow_succ]
      omega
    have hb := Nat.mul_le_mul_right (2^(N.natAbs.size+1)) (Nat.one_le_of_lt hD)
    exact ha.trans (by simpa only [one_mul] using hb)
  · have hf : (4 : ℚ)^(N.natAbs.size+1+1) =
        (2 : ℚ)^(2*(N.natAbs.size+1+1)) := by
      rw [pow_mul]
      norm_num
    rw [hf,pow_add]
    field_simp

/-- On the original canonical rational encoding the physical outputs are
exactly the existing algorithm's selected parameters and Taylor denominator. -/
theorem rational_phase_parameters_execution (θ : ℚ) (R : ℕ) :
    let run := phaseParametersMachineRun θ.num θ.den R
    run.tapes 3 = (phaseScale θ).bits ∧
    run.tapes 4 = (phasePrecision θ R).bits ∧
    run.tapes 5 = (θ.den*2^(phaseScale θ)).bits := by
  simpa only [phaseScale,phasePrecision] using
    phase_parameters_machine_outputs θ.num θ.den R θ.den_pos

/-- Adequacy of the generated parameters for the existing mathematical phase
specification. This is NOT an execution claim for the still missing record producer. -/
theorem rational_phase_parameters_error_spec (θ : ℚ) (R : ℕ) :
    let run := phaseParametersMachineRun θ.num θ.den R
    let k := binaryLSBValue (run.tapes 3)
    let p := binaryLSBValue (run.tapes 4)
    ‖gaussianRatComplex (integerDyadicValue p (integerPhase θ k p)) -
      Complex.exp (Complex.I*(θ : ℂ))‖ ≤ 1/(2 : ℝ)^R := by
  obtain ⟨hk,hp,_⟩ := rational_phase_parameters_execution θ R
  dsimp only at hk hp ⊢
  rw [hk,hp]
  simp only [binary_lsb_value_bits]
  exact integer_phase_automatic_error θ R

/-- All selection costs measured in the sizes of the supplied inputs, including
binary R. The potentially large numeric precision is not used as a loop bound. -/
theorem phase_parameters_machine_budget (N : ℤ) (D R : ℕ) :
    binaryPhaseParametersBudget N.natAbs.bits D.bits R.bits =
      128*(N.natAbs.size+D.size+R.size+1)^2 := by
  simp only [binaryPhaseParametersBudget,Nat.size_eq_bits_len]

end QuantumAlgorithmResearch.LCHSCommutatorScaling
