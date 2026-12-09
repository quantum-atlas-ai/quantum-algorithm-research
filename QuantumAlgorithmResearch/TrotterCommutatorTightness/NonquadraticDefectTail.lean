import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticDefectMatching
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticDefectCoefficientBounds
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticFactorialTail
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! A perturbation-preserving, N-linear Taylor remainder of the actual
original left-generator defect on a time window independent of N. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

def originalDefectTailConstant (k : ℕ) : ℝ :=
  27*(5 : ℝ)^k*prefixConeRate k^(2*k+3)/((2*k+3).factorial : ℝ)

theorem originalDefectTailConstant_pos (k : ℕ) : 0 < originalDefectTailConstant k := by
  unfold originalDefectTailConstant
  exact div_pos (mul_pos (mul_pos (by norm_num) (by positivity))
    (pow_pos (prefixConeRate_pos k) _)) (by positivity)

/-- A global analytic remainder at the actual first unmatched coefficient.
The exponential rate and all constants depend on k, not on system size. -/
theorem originalDefect_taylor_tail (N k : ℕ) (ε g t : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    ‖(pfLeftGenerator (recursiveSuzukiGenerators (input N ε g) k) t -
        hamiltonian N ε g) -
      t^(2*(k+1)) • (((2*k+3 : ℕ) : ℝ) • originalLeading N k ε g)‖ ≤
      ((N : ℝ)*|ε| *(9*(5 : ℝ)^k)) * (|t| *prefixConeRate k)^(2*k+3) /
        ((2*k+3).factorial : ℝ) * Real.exp (|t| *prefixConeRate k) := by
  have h := factorialSeries_taylor_tail
    (fun n => jointEval ε g (originalDefectCoefficient N k n))
    (pfLeftGenerator (recursiveSuzukiGenerators (input N ε g) k) t - hamiltonian N ε g)
    ((N : ℝ)*|ε| *(9*(5 : ℝ)^k)) (prefixConeRate k) t (2*k+3)
    (originalDefectCoefficient_hasSum N k ε g t) (by positivity) (prefixConeRate_pos k).le
    (fun n => originalDefectCoefficient_eval_norm N k n ε g hε hg)
  rw [originalDefectCoefficient_truncation] at h
  exact h

/-- On the uniform local window, the actual defect minus its genuine
leading term has an N|epsilon| remainder one order higher. Signed time and
perturbation and all zero endpoints are retained. -/
theorem originalDefect_taylor_tail_small_window (N k : ℕ) (ε g t : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) (ht : |t| ≤ (prefixConeRate k)⁻¹) :
    ‖(pfLeftGenerator (recursiveSuzukiGenerators (input N ε g) k) t -
        hamiltonian N ε g) -
      t^(2*(k+1)) • (((2*k+3 : ℕ) : ℝ) • originalLeading N k ε g)‖ ≤
      (N : ℝ)*|ε| *originalDefectTailConstant k*|t|^(2*k+3) := by
  have h := factorialSeries_taylor_tail_small_window
    (fun n => jointEval ε g (originalDefectCoefficient N k n))
    (pfLeftGenerator (recursiveSuzukiGenerators (input N ε g) k) t - hamiltonian N ε g)
    ((N : ℝ)*|ε| *(9*(5 : ℝ)^k)) (prefixConeRate k) t (2*k+3)
    (originalDefectCoefficient_hasSum N k ε g t) (by positivity) (prefixConeRate_pos k)
    (fun n => originalDefectCoefficient_eval_norm N k n ε g hε hg) ht
  rw [originalDefectCoefficient_truncation] at h
  exact h.trans_eq (by unfold originalDefectTailConstant; ring)

#print axioms originalDefectTailConstant
#print axioms originalDefectTailConstant_pos
#print axioms originalDefect_taylor_tail
#print axioms originalDefect_taylor_tail_small_window
end TrotterNonquadraticResearch
