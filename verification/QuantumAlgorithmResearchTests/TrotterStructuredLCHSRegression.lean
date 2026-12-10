import QuantumAlgorithmResearch.TrotterDissipation.StructuredLCHSConsumer
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-! Independent full actual-exponential success contract and physical consumers
for a=3, omega=5, nu=4, including time zero and negative-time normalization. -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.TrotterStructuredLCHS
open Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling QuantumAlgorithmResearch.TrotterDissipation
open scoped Matrix.Norms.L2Operator

def G101 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (P Q : Matrix I I ℂ) (a ω ν t : ℝ),
    P.IsHermitian → Q.IsHermitian →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    0 < a → a < ω → 0 < ν → ν ^ 2 = ω ^ 2 - a ^ 2 →
    let M := physicalEvolutionEquiv P Q a ω t
    let R := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (a * (Real.sin (ν * t) / ν))
    let κfam := (ω + a) / ν
    let Kcanonical := fun _ : Unit => optimalBranch M
    M.toContinuousLinearMap = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (physicalEvolution P Q a ω t) ∧
    ‖M.toContinuousLinearMap‖ = Real.exp (-a * t) * R ∧
    ‖M.symm.toContinuousLinearMap‖ = Real.exp (a * t) * R ∧
    conditionNumber M = R ^ 2 ∧
    (∀ (J : Type) [Fintype J]
        (K : J → EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (p : ℝ),
      TotalPureOutput M K → TraceContractive K → UniformSuccess K p →
        p ≤ (R⁻¹) ^ 4) ∧
    TotalPureOutput M Kcanonical ∧
    TraceContractive Kcanonical ∧
    UniformSuccess Kcanonical ((R⁻¹) ^ 4) ∧
    UniformSuccess Kcanonical ((κfam⁻¹) ^ 4) ∧
    optimalBranch M = (R⁻¹ : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν))

example : G101 := structured_lchs_success
#print axioms QuantumAlgorithmResearch.TrotterDissipation.structured_lchs_success

private theorem x_hermitian : PauliX.IsHermitian :=
  permMatrix_conjTranspose Bool.not_not
private theorem z_hermitian : PauliZ.IsHermitian := pauliZ_conjTranspose
private theorem x_square : PauliX * PauliX = 1 := by
  ext i j
  cases i <;> cases j <;>
    norm_num [PauliX, permMatrix, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
private theorem xz_anticommute : PauliX * PauliZ = -(PauliZ * PauliX) := by
  ext i j
  cases i <;> cases j <;>
    norm_num [PauliX, permMatrix, PauliZ, Matrix.mul_apply, Fintype.sum_bool]

/-- The source target in this test is the actual exponential, not a polynomial
equivalence carrying an externally supplied norm or success certificate. -/
theorem physical_success_bound (t : ℝ) (J : Type) [Fintype J]
    (K : J → EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) (p : ℝ)
    (h : TotalPureOutput (physicalEvolutionEquiv PauliX PauliZ 3 5 t) K)
    (hc : TraceContractive K) (hp : UniformSuccess K p) :
    p ≤ (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (3 * (Real.sin (4 * t) / 4)))⁻¹ ^ 4 := by
  have hg := (show G101 from structured_lchs_success) Bool PauliX PauliZ 3 5 4 t
    x_hermitian z_hermitian x_square pauliZ_mul_self xz_anticommute
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact hg.2.2.2.2.1 J K p h hc hp

/-- The same actual canonical successful operator has both the exact-time
guarantee and the family-uniform probability 1/16, not a coefficient-mass bound. -/
theorem physical_canonical (t : ℝ) :
    let M := physicalEvolutionEquiv PauliX PauliZ 3 5 t
    let R := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (3 * (Real.sin (4 * t) / 4))
    let K := fun _ : Unit => optimalBranch M
    TotalPureOutput M K ∧ TraceContractive K ∧
    UniformSuccess K ((R⁻¹) ^ 4) ∧ UniformSuccess K (1 / 16) ∧
    optimalBranch M = (R⁻¹ : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep PauliX PauliZ 3 5 (Real.cos (4 * t)) (Real.sin (4 * t) / 4)) := by
  have hg := (show G101 from structured_lchs_success) Bool PauliX PauliZ 3 5 4 t
    x_hermitian z_hermitian x_square pauliZ_mul_self xz_anticommute
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa only [show (((5 + 3 : ℝ) / 4)⁻¹) ^ 4 = 1 / 16 by norm_num] using
    hg.2.2.2.2.2

/-- Negative time still has a contractive normalized successful branch. No
contractivity assertion about the unnormalized negative-time evolution is used. -/
example : TraceContractive (fun _ : Unit =>
    optimalBranch (physicalEvolutionEquiv PauliX PauliZ 3 5 (-1))) :=
  (physical_canonical (-1)).2.1

private theorem zero_time_matrix : physicalEvolution PauliX PauliZ 3 5 0 = 1 := by
  simp [physicalEvolution]

/-- At t=0 the actual matrix exponential, bundled target and canonical branch
are identities, and the condition number is one. -/
theorem zero_time_consumer :
    physicalEvolution PauliX PauliZ 3 5 0 = 1 ∧
    (physicalEvolutionEquiv PauliX PauliZ 3 5 0).toContinuousLinearMap = 1 ∧
    optimalBranch (physicalEvolutionEquiv PauliX PauliZ 3 5 0) = 1 ∧
    conditionNumber (physicalEvolutionEquiv PauliX PauliZ 3 5 0) = 1 := by
  have hg := (show G101 from structured_lchs_success) Bool PauliX PauliZ 3 5 4 0
    x_hermitian z_hermitian x_square pauliZ_mul_self xz_anticommute
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨zero_time_matrix, ?_, ?_, ?_⟩
  · simpa only [zero_time_matrix, map_one] using hg.1
  · simpa [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius, Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep] using hg.2.2.2.2.2.2.2.2.2
  · simpa [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius] using hg.2.2.2.1

example : UniformSuccess (fun _ : Unit =>
    optimalBranch (physicalEvolutionEquiv PauliX PauliZ 3 5 0)) 1 := by
  simpa [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius] using (physical_canonical 0).2.2.1

#print axioms physical_success_bound
#print axioms physical_canonical
#print axioms zero_time_consumer

end Qatlib.Tests.TrotterStructuredLCHS
