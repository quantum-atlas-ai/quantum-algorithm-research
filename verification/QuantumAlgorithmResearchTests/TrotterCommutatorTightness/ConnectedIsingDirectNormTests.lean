import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingDirectNorm
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch.Tests
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- No frame, logarithm or spectral data is supplied to this actual-rho consumer. -/
theorem direct_original_quadratic_bound (n : ℕ) (K : SingleParticle n)
    (hK : ∀ p q, K p q = -K q p) :
    ‖rho K‖ ≤ (n : ℝ)/2 * ‖K‖ ∧ Matrix.trace (rho K) = 0 :=
  ⟨rho_norm_le_half_sites K hK, rho_trace_zero K hK⟩

theorem actual_real_combination_norm (n : ℕ) (v : MajoranaIndex n → ℝ) :
    ‖majoranaCombination v‖ =
      ‖(EuclideanSpace.equiv (MajoranaIndex n) ℝ).symm v‖ :=
  combination_norm_euclidean v

theorem actual_euler_sign (n : ℕ) (K : SingleParticle n)
    (hK : ∀ p q, K p q = -K q p) :
    (∑ r, majorana r * (rho K * majorana r - majorana r * rho K)) =
      (-4 : ℝ) • rho K := rho_euler K hK

/-- The empty coefficient space still acts on the actual one-dimensional register. -/
theorem empty_quadratic_zero (K : SingleParticle 0) : rho K = 0 := by
  have hK : IsSkew K := by
    intro p _
    exact Fin.elim0 p.1
  have h := rho_norm_le_half_sites K hK
  norm_num at h
  exact h

#print axioms direct_original_quadratic_bound
#print axioms actual_real_combination_norm
#print axioms actual_euler_sign
#print axioms empty_quadratic_zero
end TrotterConnectedIsingResearch.Tests
