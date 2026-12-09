import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeErrorSeries
import Mathlib.Analysis.Complex.ExponentialBounds
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
/-! The original explicit epsilon-uniform Taylor remainder at every order. -/
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem timeErrorCoefficient_low (k n : ℕ) (ε : ℝ) (hn : n ≤ 2*(k+1)) :
    timeErrorCoefficient k n ε=0 := by
  unfold timeErrorCoefficient
  rw [recursive_suzuki_all_even_order_coefficients (Fin 2) [nearA ε,nearB ε] k n hn]
  simp only [List.sum_cons,List.sum_nil,add_zero,near_sum,sub_self]

theorem timeErrorCoefficient_leading_sum (k : ℕ) (ε h : ℝ) :
    (∑ n ∈ Finset.range (2*k+4),h^n • timeErrorCoefficient k n ε) =
      h^(2*k+3) • normalizedDefect k ε := by
  rw [Finset.sum_eq_single_of_mem (2*k+3) (by simp)]
  · rw [leading_timeError_eq]
  · intro n hn hne
    have hlow : n ≤ 2*(k+1) := by have := Finset.mem_range.mp hn; omega
    rw [timeErrorCoefficient_low k n ε hlow,smul_zero]

def remainderMassBound (k : ℕ) : ℝ :=
  3*(coefficientMassBound k^(2*k+4)+1)/((2*k+4).factorial : ℝ)

theorem remainderMassBound_pos (k : ℕ) : 0 < remainderMassBound k := by
  have hm : 0 < coefficientMassBound k := lt_of_lt_of_le (by norm_num) (coefficientMassBound_ge_two k)
  unfold remainderMassBound
  positivity

theorem near_uniform_remainder (k : ℕ) (ε h : ℝ) (hε : |ε| ≤ 1)
    (hh : |h| ≤ 1/coefficientMassBound k) :
    ‖suzukiExponentialWord (recursiveSuzukiGenerators [nearA ε,nearB ε] k) h -
        NormedSpace.exp (h • (ε • axisY)) - h^(2*k+3) • normalizedDefect k ε‖ ≤
      |ε| * remainderMassBound k * |h|^(2*k+4) := by
  have hm : 0 < coefficientMassBound k := lt_of_lt_of_le (by norm_num) (coefficientMassBound_ge_two k)
  have hM : 1 ≤ coefficientMassBound k := le_trans (by norm_num) (coefficientMassBound_ge_two k)
  have hprod : |h| *coefficientMassBound k ≤ 1 := (le_div_iff₀ hm).mp hh
  have htime : |h| ≤ 1 := hh.trans ((div_le_one hm).mpr hM)
  have heA : Real.exp (|h| *coefficientMassBound k) ≤ 3 :=
    (Real.exp_le_exp.mpr hprod).trans Real.exp_one_lt_three.le
  have heB : Real.exp |h| ≤ 3 :=
    (Real.exp_le_exp.mpr htime).trans Real.exp_one_lt_three.le
  have ht := near_error_taylor_tail k (2*k+4) ε h hε
  rw [timeErrorCoefficient_leading_sum] at ht
  apply ht.trans
  calc
    _ ≤ |ε| * (((|h| *coefficientMassBound k)^(2*k+4)/((2*k+4).factorial : ℝ))*3 +
        (|h|^(2*k+4)/((2*k+4).factorial : ℝ))*3) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg ε)
      exact add_le_add
        (mul_le_mul_of_nonneg_left heA (by positivity))
        (mul_le_mul_of_nonneg_left heB (by positivity))
    _ = _ := by rw [remainderMassBound,mul_pow]; ring

/-- Literal original single-segment execution; the ideal exponent is the same
input sum and the leading coefficient is the actual normalized defect. -/
theorem original_near_uniform_remainder (k : ℕ) (ε h : ℝ) (hε : |ε| ≤ 1)
    (hh : |h| ≤ 1/coefficientMassBound k) :
    ‖(recursiveSuzukiWord [nearA ε,nearB ε] k h 1).prod -
        NormedSpace.exp (h • (nearA ε+nearB ε)) -
          h^(2*k+3) • normalizedDefect k ε‖ ≤
      |ε| * remainderMassBound k * |h|^(2*k+4) := by
  have hw : (recursiveSuzukiWord [nearA ε,nearB ε] k h 1).prod =
      suzukiExponentialWord (recursiveSuzukiGenerators [nearA ε,nearB ε] k) h := by
    simp [recursiveSuzukiWord,suzukiExponentialWord]
  rw [hw,near_sum]
  exact near_uniform_remainder k ε h hε hh

#print axioms timeErrorCoefficient_low
#print axioms near_uniform_remainder
#print axioms original_near_uniform_remainder
end TrotterNearOppositeResearch
