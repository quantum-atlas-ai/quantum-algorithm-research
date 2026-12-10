module

public import QuantumAlgorithmResearch.NsdeWiener.SignedTriangularGridBudget

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite consumers of the signed triangular grid risk certificates
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerSignedTriangularGridBudgetRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- On an elliptic guard slice, the finite Gaussian mass of cells with
a large ordinate residual is bounded using the actual normalized
Hermite expansion. The enclosure supplies the slice's geometric volume. -/
theorem guarded_ellipse_failure_mass_le
    {I : Type*} (region : Finset I) (volume x y z : I → ℝ) (coeff : Fin 10 → ℝ)
    (endpointWidth ordinateWidth endpointScale d₁ d₂ threshold : ℝ)
    (hThreshold : 0 < threshold)
    (hVolume : ∀ i ∈ region, 0 ≤ volume i)
    (hEnclosure : (∑ i ∈ region, volume i) ≤
      Real.pi * endpointWidth * ordinateWidth / (endpointScale * Real.sqrt (d₁ * d₂)))
    (hLarge : ∀ i ∈ region,
      threshold ≤ |∑ j, coeff j * threeGaussianQuadraticBasis (x i) (y i) (z i) j|) :
    (∑ i ∈ region, volume i * Real.exp (-(((x i) ^ 2 + (y i) ^ 2 + (z i) ^ 2) / 2))) ≤
      (4 * (Real.pi * endpointWidth * ordinateWidth / (endpointScale * Real.sqrt (d₁ * d₂))) *
        (∑ j, coeff j ^ 2)) / threshold ^ 2 := by
  let weight (i : I) := volume i * Real.exp (-(((x i) ^ 2 + (y i) ^ 2 + (z i) ^ 2) / 2))
  let residual (i : I) := ∑ j, coeff j * threeGaussianQuadraticBasis (x i) (y i) (z i) j
  apply (le_div_iff₀ (sq_pos_of_pos hThreshold)).2
  change (∑ i ∈ region, weight i) * threshold ^ 2 ≤ _
  rw [Finset.sum_mul]
  have hMoment := three_gaussian_quadratic_weighted_sum_le region volume x y z coeff
    (Real.pi * endpointWidth * ordinateWidth / (endpointScale * Real.sqrt (d₁ * d₂)))
    hVolume hEnclosure
  refine le_trans ?_ hMoment
  apply Finset.sum_le_sum
  intro i hi
  have hSq : threshold ^ 2 ≤ residual i ^ 2 := by
    calc
      _ ≤ |residual i| ^ 2 := pow_le_pow_left₀ hThreshold.le (hLarge i hi) 2
      _ = _ := sq_abs _
  exact mul_le_mul_of_nonneg_left hSq (mul_nonneg (hVolume i hi) (Real.exp_nonneg _))

/-- With a half-length cell and unit damping, the specific scaled Itô
input annihilates both observed moments and has the stated normalized
response energy. The endpoint value is zero before extension by zero. -/
theorem half_cell_hidden_ito_energy_and_moments :
    gridHiddenResponse 1 = 0 ∧
    (∫ u in (0 : ℝ)..1, gridHiddenSlope u + (1 / 2) * gridHiddenResponse u) = 0 ∧
    (∫ u in (0 : ℝ)..1, u * (gridHiddenSlope u + (1 / 2) * gridHiddenResponse u)) = 0 ∧
    ((1 / 2 : ℝ) ^ 2 * (∫ u in (0 : ℝ)..1, gridHiddenResponse u ^ 2)) /
      ((∫ u in (0 : ℝ)..1, gridHiddenSlope u ^ 2) +
        (1 / 2 : ℝ) ^ 2 * (∫ u in (0 : ℝ)..1, gridHiddenResponse u ^ 2)) = 1 / 361 := by
  obtain ⟨_, hEnd, hMass, hFirst⟩ := grid_hidden_response_input_moments 1 (1 / 2)
  refine ⟨hEnd, by simpa only [one_mul] using hMass, by simpa only [one_mul] using hFirst, ?_⟩
  rw [grid_hidden_response_unit_energies.1, grid_hidden_response_unit_energies.2]
  norm_num

end QuantumAlgorithmResearchTests.NsdeWienerSignedTriangularGridBudgetRegression
