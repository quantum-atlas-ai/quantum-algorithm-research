import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositePolynomialDefect
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
/-! The original explicit perturbation window, now on the actual normalized
matrix defect at every even Suzuki order. -/
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterNearOppositeResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

def perturbationWindow (k : ℕ) : ℝ :=
  min 1 (leadingConstant k/(2*coefficientEnvelope k (2*k+3)))

theorem perturbationWindow_pos (k : ℕ) : 0 < perturbationWindow k := by
  unfold perturbationWindow
  exact lt_min (by norm_num)
    (div_pos (leadingConstant_pos k) (mul_pos (by norm_num) (coefficientEnvelope_pos k _)))

theorem perturbationWindow_le_one (k : ℕ) : perturbationWindow k ≤ 1 := min_le_left _ _

theorem normalizedDefect_upper (k : ℕ) (ε : ℝ) (hε : |ε| ≤ 1) :
    ‖normalizedDefect k ε‖ ≤ |ε| * coefficientEnvelope k (2*k+3) := by
  simpa only [leading_timeError_eq] using timeErrorCoefficient_epsilon_bound k (2*k+3) ε hε

theorem normalizedDefect_lower (k : ℕ) (ε : ℝ) (hε : |ε| ≤ perturbationWindow k) :
    |ε| * leadingConstant k/2 ≤ ‖normalizedDefect k ε‖ := by
  have hunit : |ε| ≤ 1 := hε.trans (perturbationWindow_le_one k)
  have hratio : |ε| ≤ leadingConstant k/(2*coefficientEnvelope k (2*k+3)) :=
    hε.trans (min_le_right _ _)
  have hpos := coefficientEnvelope_pos k (2*k+3)
  have hmul : |ε| * (2*coefficientEnvelope k (2*k+3)) ≤ leadingConstant k :=
    (le_div_iff₀ (by positivity)).mp hratio
  have hlin : |ε| * coefficientEnvelope k (2*k+3) ≤ leadingConstant k/2 := by
    nlinarith only [hmul]
  have hrem := normalizedDefect_linear_remainder k ε hunit
  have hrem' : ε^2 * coefficientEnvelope k (2*k+3) ≤ |ε| * leadingConstant k/2 := by
    calc
      _ = |ε| * (|ε| * coefficientEnvelope k (2*k+3)) := by rw [← sq_abs]; ring
      _ ≤ |ε| * (leadingConstant k/2) := mul_le_mul_of_nonneg_left hlin (abs_nonneg ε)
      _ = _ := by ring
  have he : ε • ((-leadingConstant k) • axisY) =
      normalizedDefect k ε-(normalizedDefect k ε-ε • ((-leadingConstant k) • axisY)) := by abel
  have hn := norm_sub_le (normalizedDefect k ε)
    (normalizedDefect k ε-ε • ((-leadingConstant k) • axisY))
  rw [← he,norm_smul,Real.norm_eq_abs,leading_derivative_norm] at hn
  linarith

theorem normalizedDefect_two_sided (k : ℕ) (ε : ℝ) (hε : |ε| ≤ perturbationWindow k) :
    |ε| * leadingConstant k/2 ≤ ‖normalizedDefect k ε‖ ∧
      ‖normalizedDefect k ε‖ ≤ |ε| * coefficientEnvelope k (2*k+3) :=
  ⟨normalizedDefect_lower k ε hε,
    normalizedDefect_upper k ε (hε.trans (perturbationWindow_le_one k))⟩

theorem normalizedDefect_ne_zero (k : ℕ) (ε : ℝ) (hε : ε ≠ 0)
    (hwindow : |ε| ≤ perturbationWindow k) : normalizedDefect k ε ≠ 0 := by
  apply norm_ne_zero_iff.mp
  apply ne_of_gt
  exact (div_pos (mul_pos (abs_pos.mpr hε) (leadingConstant_pos k)) (by norm_num)).trans_le
    (normalizedDefect_lower k ε hwindow)

theorem coefficientEnvelope_zero_three : coefficientEnvelope 0 3=3/2 := by
  norm_num [coefficientEnvelope,coefficientMassBound]

theorem perturbationWindow_zero : perturbationWindow 0=1/72 := by
  rw [perturbationWindow,leadingConstant_zero]
  norm_num [coefficientEnvelope,coefficientMassBound]

#print axioms perturbationWindow_pos
#print axioms normalizedDefect_lower
#print axioms normalizedDefect_two_sided
#print axioms normalizedDefect_ne_zero
#print axioms perturbationWindow_zero
end TrotterNearOppositeResearch
