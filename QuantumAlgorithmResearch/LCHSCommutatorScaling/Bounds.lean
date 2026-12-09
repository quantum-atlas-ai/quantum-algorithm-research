import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Algebra
import QuantumAlgorithmResearch.LCHSCommutatorScaling.Circuit
import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
import Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.ReferenceError.RefTraceError

/-! # Hilbert norm bounds for the actual rescaled LCU

The coefficient mass controls both the forward operator and the inverse action.
On the oscillatory parameter curve this mass has a time-independent upper bound.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The actual three-term coefficient mass, including the phase on the `P` term. -/
theorem rescaled_mass_eq (a ω c s : ℝ) :
    coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) = |c| + (|ω| + |a|) * |s| := by
  simp [coefficientMass, Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients, Fin.sum_univ_succ,
    Complex.norm_real, Real.norm_eq_abs]
  ring

/-- Reversing the odd coefficient does not change the LCU mass. -/
theorem rescaled_mass_neg (a ω c s : ℝ) :
    coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c (-s)) =
      coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) := by
  rw [rescaled_mass_eq, rescaled_mass_eq, abs_neg]

/-- The finite sum of actual unitary branches has norm at most its coefficient mass. -/
theorem rescaled_norm_le_mass (P Q : Matrix I I ℂ) (a ω c s : ℝ)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ) :
    ‖Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s‖ ≤ coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) := by
  rw [← rescaled_weighted_sum_eq P Q a ω c s]
  calc
    ‖∑ j : Fin 3, Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s j • Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q j‖
        ≤ ∑ j : Fin 3, ‖Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s j • Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, ‖Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s j‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (l2_norm_unitary_le_one (rescaledUnitaries_unitary P Q hP hQ j))
    _ = coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) := rfl

/-- G7: the same actual mass controls the forward norm and the inverse action.
No nonempty-register premise or assumed lower singular-value bound is needed. -/
theorem rescaled_norm_and_inverse_bound (P Q : Matrix I I ℂ) (a ω c s : ℝ)
    (hPu : P ∈ Matrix.unitaryGroup I ℂ) (hQu : Q ∈ Matrix.unitaryGroup I ℂ)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hcs : c ^ 2 + (ω ^ 2 - a ^ 2) * s ^ 2 = 1) :
    ‖Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s‖ ≤ coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) ∧
      ∀ v : Qatlib.Foundations.PureStateMath.QState I,
        ‖toEuclidean_fromVec v‖ ≤ coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) *
          ‖toEuclidean_fromVec (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s *ᵥ v)‖ := by
  refine ⟨rescaled_norm_le_mass P Q a ω c s hPu hQu, ?_⟩
  intro v
  have hInv := (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep_inverse P Q a ω c s hP hQ hPQ hcs).1
  have hact := l2_norm_mulVec_fromVec_le (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c (-s))
    (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s *ᵥ v)
  rw [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec] at hact
  have hbound := rescaled_norm_le_mass P Q a ω c (-s) hPu hQu
  rw [rescaled_mass_neg] at hbound
  exact hact.trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))

/-- G8: the conservative mass bound is independent of the evolution time. -/
theorem rescaled_time_mass_bound (a ω ν t : ℝ) (hν : 0 < ν) :
    coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω (Real.cos (ν * t))
      (Real.sin (ν * t) / ν)) ≤ 1 + (|ω| + |a|) / ν := by
  rw [rescaled_mass_eq]
  have hs : |Real.sin (ν * t) / ν| ≤ 1 / ν := by
    rw [abs_div, abs_of_pos hν]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hν.le
  calc
    |Real.cos (ν * t)| + (|ω| + |a|) * |Real.sin (ν * t) / ν|
        ≤ 1 + (|ω| + |a|) * (1 / ν) :=
      add_le_add (Real.abs_cos_le_one _) (mul_le_mul_of_nonneg_left hs
        (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    _ = 1 + (|ω| + |a|) / ν := by ring

end QuantumAlgorithmResearch.LCHSCommutatorScaling
