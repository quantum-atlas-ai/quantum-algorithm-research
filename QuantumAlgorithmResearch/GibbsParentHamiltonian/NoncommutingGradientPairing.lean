import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingPauliGradient
import QuantumAlgorithmResearch.GibbsParentHamiltonian.KmsGradientCauchy
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily


/-!
# Noncommuting interaction pairings for the complete physical Pauli gradient

This consumes the actual all-axis double-commutator estimate through KMS
Cauchy. Local modular multiplier bounds remain explicit. No pairwise
interaction commutation, global Hamiltonian norm, or parent-comparison
hypothesis is supplied. A time derivative theorem is a separate statement.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The actual interaction part of the weighted gradient derivative has a
local complete-axis bound; no pairwise commutation premise is used. -/
theorem noncommutingPauliProduct_gradientPairing_le
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (K M : ℝ) (hK0 : 0 ≤ K) (hM : 1 ≤ M)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsharp : ∀ p : Fin n × Fin 3, ‖sharp ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3, ‖flat ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M) :
    |2 * ∑ p : Fin n × Fin 3, (kmsInner ρ
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
      (Complex.I • ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
        pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
          pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)))).re| ≤
      2 * Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 * (M ^ (k - 1)) ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm ρ
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 := by
  let V (p : Fin n × Fin 3) := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p
  let W (p : Fin n × Fin 3) := Complex.I •
    ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
      pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
      Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
        pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
  have hbound : (∑ p, kmsNorm ρ (W p) ^ 2) ≤
      (8 * (k : ℝ) ^ 2 * K ^ 2 * (M ^ (k - 1)) ^ 2) * ∑ p, kmsNorm ρ (V p) ^ 2 := by
    simp only [W, kmsNorm_smul_source, Complex.norm_I, one_mul]
    exact noncommutingPauliProduct_doubleCommutatorGradient_le w J hρ Y K M hK0 hM k hk
      hK hsharp hflat
  have h := abs_sum_re_kmsInner_le_sqrt_bound_source ρ V W
    (8 * (k : ℝ) ^ 2 * K ^ 2 * (M ^ (k - 1)) ^ 2) (by positivity) hbound
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
