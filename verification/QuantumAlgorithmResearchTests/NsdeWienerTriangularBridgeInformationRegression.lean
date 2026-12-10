module

public import QuantumAlgorithmResearch.NsdeWiener.TriangularBridgeInformation

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict consumers for the triangular bridge information lower bound
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerTriangularBridgeInformationRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- Any affine combination of the two observation kernels misses the
Legendre direction, whose normalized primitive has energy one over forty-two. -/
theorem affine_observation_null_and_primitive_energy (a b : ℝ) :
    (∫ x in (0 : ℝ)..1, (a + b * (1 / 2 - x)) * (6 * x ^ 2 - 6 * x + 1)) = 0 ∧
    (∫ x in (0 : ℝ)..1, (Real.sqrt 5 * (2 * x ^ 3 - 3 * x ^ 2 + x)) ^ 2) = 1 / 42 := by
  obtain ⟨hEndpoint, hArea, _, hPrimitive⟩ := hidden_bridge_legendre_integrals
  constructor
  · have hI : Continuous (fun x : ℝ => 6 * x ^ 2 - 6 * x + 1) := by fun_prop
    have hJ : Continuous (fun x : ℝ => (1 / 2 - x) * (6 * x ^ 2 - 6 * x + 1)) := by
      fun_prop
    calc
      _ = ∫ x in (0 : ℝ)..1,
          a * (6 * x ^ 2 - 6 * x + 1) + b * ((1 / 2 - x) * (6 * x ^ 2 - 6 * x + 1)) := by
        apply intervalIntegral.integral_congr
        intro x _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add ((hI.intervalIntegrable 0 1).const_mul a)
            ((hJ.intervalIntegrable 0 1).const_mul b),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hEndpoint, hArea, mul_zero, mul_zero, add_zero]
  · have hsqrt : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by positivity)
    calc
      _ = ∫ x in (0 : ℝ)..1, 5 * (2 * x ^ 3 - 3 * x ^ 2 + x) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro x _
        change (Real.sqrt 5 * (2 * x ^ 3 - 3 * x ^ 2 + x)) ^ 2 = _
        simp only [mul_pow, hsqrt]
      _ = _ := by rw [intervalIntegral.integral_const_mul, hPrimitive]; ring

/-- The diagonal response at each cell forces a cubic-in-step lower bound
on the conditional second moment once the Gaussian identity is available. -/
theorem triangular_hidden_bridge_second_moment_lower
    (m : ℕ) (h T gain secondMoment : ℝ) (hh : 0 ≤ h) (hg : 0 ≤ gain)
    (hT : T = (m : ℝ) * h) (A : Fin m → Fin m → ℝ)
    (hdiag : ∀ i, gain * h ^ 2 / 168 ≤ |A i i|)
    (hmoment : 2 * ∑ i, ∑ j, A i j ^ 2 ≤ secondMoment) :
    2 * (gain / 168) ^ 2 * T * h ^ 3 ≤ secondMoment := by
  calc
    _ = 2 * (Fintype.card (Fin m) : ℝ) * (gain * h ^ 2 / 168) ^ 2 := by
      rw [hT, Fintype.card_fin]
      ring
    _ ≤ 2 * ∑ i, ∑ j, A i j ^ 2 :=
      twice_frobenius_sq_ge_diagonal_cells A _
        (div_nonneg (mul_nonneg hg (pow_nonneg hh 2)) (by positivity)) hdiag
    _ ≤ _ := hmoment

end QuantumAlgorithmResearchTests.NsdeWienerTriangularBridgeInformationRegression
