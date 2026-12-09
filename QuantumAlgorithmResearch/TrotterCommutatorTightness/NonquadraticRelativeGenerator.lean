import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticDefectTail
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLeadingTransport
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! The genuine generator of the relative word is approximated by the
derivative of its exponential leading centre with an N-linear error. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

def originalRelativeGenerator (N k : ℕ) (ε g t : ℝ) : RegisterMatrix N :=
  pfConjExp (hamiltonian N ε g)
    (pfLeftGenerator (recursiveSuzukiGenerators (input N ε g) k) t - hamiltonian N ε g) (-t)

def relativeGeneratorTailConstant (k : ℕ) : ℝ :=
  originalDefectTailConstant k + ((2*k+3 : ℕ) : ℝ)*leadingCommutatorConstant k

theorem relativeGeneratorTailConstant_pos (k : ℕ) : 0 < relativeGeneratorTailConstant k := by
  exact add_pos_of_pos_of_nonneg (originalDefectTailConstant_pos k)
    (mul_nonneg (Nat.cast_nonneg _) (leadingCommutatorConstant_nonneg k))

/-- The target is the actual conjugated left defect, not an independently
supplied error matrix. The transport term uses [H,D] before aggregation. -/
theorem originalRelativeGenerator_tail (N k : ℕ) (ε g t : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) (ht : |t| ≤ (prefixConeRate k)⁻¹) :
    ‖originalRelativeGenerator N k ε g t -
      t^(2*(k+1)) • (((2*k+3 : ℕ) : ℝ) • originalLeading N k ε g)‖ ≤
      (N : ℝ)*|ε| *relativeGeneratorTailConstant k*|t|^(2*k+3) := by
  let H := hamiltonian N ε g
  let D := originalLeading N k ε g
  let R := pfLeftGenerator (recursiveSuzukiGenerators (input N ε g) k) t-H
  let a : ℝ := t^(2*(k+1))
  let d : ℝ := ((2*k+3 : ℕ) : ℝ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have he : pfConjExp H R (-t)-a • (d • D) =
      pfConjExp H (R-a • (d • D)) (-t) +
        a • (d • (pfConjExp H D (-t)-D)) := by
    simp only [pfConjExp,mul_sub,sub_mul,smul_sub,Matrix.smul_mul,Matrix.mul_smul]
    abel
  have hR : ‖pfConjExp H (R-a • (d • D)) (-t)‖ ≤
      (N : ℝ)*|ε| *originalDefectTailConstant k*|t|^(2*k+3) :=
    (pfConjExp_norm_skew H _ (-t) (hamiltonian_antiHermitian N ε g)).trans
      (originalDefect_taylor_tail_small_window N k ε g t hε hg ht)
  have hD : ‖pfConjExp H D (-t)-D‖ ≤
      (N : ℝ)*|ε| *|t| *leadingCommutatorConstant k := by
    simpa only [H,D,abs_neg] using originalLeading_transport N k ε g (-t) hε hg
  have hscaled : ‖a • (d • (pfConjExp H D (-t)-D))‖ ≤
      (N : ℝ)*|ε| *(d*leadingCommutatorConstant k)*|t|^(2*k+3) := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hd]
    have ha : |a| = |t|^(2*(k+1)) := by dsimp [a]; exact abs_pow _ _
    rw [ha]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hD hd) (by positivity)).trans_eq
    rw [show 2*k+3=2*(k+1)+1 by omega,pow_succ]
    ring
  change ‖pfConjExp H R (-t)-a • (d • D)‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hR hscaled).trans_eq
    (by dsimp [relativeGeneratorTailConstant,d]; ring))

#print axioms originalRelativeGenerator
#print axioms relativeGeneratorTailConstant
#print axioms relativeGeneratorTailConstant_pos
#print axioms originalRelativeGenerator_tail
end TrotterNonquadraticResearch
