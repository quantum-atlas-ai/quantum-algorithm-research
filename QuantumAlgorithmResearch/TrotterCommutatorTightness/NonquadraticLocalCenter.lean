import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticRelativeGenerator
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLeadingStructure
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticExponentialCenter
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! The actual uncompressed original word has a unitary exponential leading
centre on a time window independent of the physical register size. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

def originalLocalCenterConstant (k : ℕ) : ℝ :=
  relativeGeneratorTailConstant k/((2*k+4 : ℕ) : ℝ)

theorem originalLocalCenterConstant_pos (k : ℕ) : 0 < originalLocalCenterConstant k :=
  div_pos (relativeGeneratorTailConstant_pos k) (by positivity)

private theorem abs_mem_zero_interval (t u : ℝ) (hu : u ∈ Set.uIcc 0 t) : |u| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [Set.uIcc_of_le ht] at hu
    rw [abs_of_nonneg hu.1,abs_of_nonneg ht]
    exact hu.2
  · rw [Set.uIcc_of_ge ht] at hu
    rw [abs_of_nonpos hu.2,abs_of_nonpos ht]
    linarith [hu.1]

/-- The centre is exp(t^d D), not its extensive linear truncation. The
actual relative word is compared directly with no matrix ODE certificate. -/
theorem originalWord_exponential_center (N k : ℕ) (ε g t : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) (ht : |t| ≤ (prefixConeRate k)⁻¹) :
    ‖NormedSpace.exp ((-t) • hamiltonian N ε g)*
        suzukiExponentialWord (recursiveSuzukiGenerators (input N ε g) k) t -
      NormedSpace.exp ((t^(2*k+3)) • originalLeading N k ε g)‖ ≤
      (N : ℝ)*|ε| *originalLocalCenterConstant k*|t|^(2*k+4) := by
  have hb := word_exponential_center_comparison
    (recursiveSuzukiGenerators (input N ε g) k)
    (hamiltonian N ε g) (originalLeading N k ε g) (2*(k+1))
    ((N : ℝ)*|ε| *relativeGeneratorTailConstant k) t
    (recursiveSuzukiGenerators_antiHermitian (input N ε g) k (input_antiHermitian N ε g))
    (hamiltonian_antiHermitian N ε g) (originalLeading_antiHermitian N k ε g)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (abs_nonneg ε))
      (relativeGeneratorTailConstant_pos k).le)
    (by
      intro u hu
      have h := originalRelativeGenerator_tail N k ε g u hε hg
        ((abs_mem_zero_interval t u hu).trans ht)
      simpa only [originalRelativeGenerator,pfConjExp,neg_neg,
        show 2*(k+1)+1=2*k+3 by omega] using h)
  have he₁ : 2*(k+1)+1=2*k+3 := by omega
  have he₂ : 2*(k+1)+2=2*k+4 := by omega
  rw [he₁,he₂] at hb
  exact hb.trans_eq (by unfold originalLocalCenterConstant; ring)

/-- Multiplying back by the actual ideal unitary gives the one-step word
comparison used by the repeated-word consumer. -/
theorem originalWord_product_center (N k : ℕ) (ε g t : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) (ht : |t| ≤ (prefixConeRate k)⁻¹) :
    ‖suzukiExponentialWord (recursiveSuzukiGenerators (input N ε g) k) t -
      NormedSpace.exp (t • hamiltonian N ε g)*
        NormedSpace.exp ((t^(2*k+3)) • originalLeading N k ε g)‖ ≤
      (N : ℝ)*|ε| *originalLocalCenterConstant k*|t|^(2*k+4) := by
  letI : NormedAlgebra ℚ (RegisterMatrix N) := NormedAlgebra.restrictScalars ℚ ℝ _
  let E := NormedSpace.exp (t • hamiltonian N ε g)
  let M := NormedSpace.exp ((-t) • hamiltonian N ε g)
  let W := suzukiExponentialWord (recursiveSuzukiGenerators (input N ε g) k) t
  let Q := NormedSpace.exp ((t^(2*k+3)) • originalLeading N k ε g)
  have hEM : E*M=1 := by
    dsimp only [E,M]
    rw [neg_smul,← NormedSpace.exp_add_of_commute
      ((Commute.refl (t • hamiltonian N ε g)).neg_right),
      add_neg_cancel,NormedSpace.exp_zero]
  have he : W-E*Q=E*(M*W-Q) := by rw [mul_sub,← mul_assoc,hEM,one_mul]
  change ‖W-E*Q‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖E‖*‖M*W-Q‖ := norm_mul_le _ _
    _ ≤ 1*‖M*W-Q‖ := mul_le_mul_of_nonneg_right
      (l2_norm_unitary_le_one
        (general_trotter_exp_unitary _ t (hamiltonian_antiHermitian N ε g))) (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact originalWord_exponential_center N k ε g t hε hg ht

#print axioms originalLocalCenterConstant
#print axioms originalLocalCenterConstant_pos
#print axioms originalWord_exponential_center
#print axioms originalWord_product_center
end TrotterNonquadraticResearch
