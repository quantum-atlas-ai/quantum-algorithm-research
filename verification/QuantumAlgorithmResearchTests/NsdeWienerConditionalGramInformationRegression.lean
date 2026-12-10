module

public import QuantumAlgorithmResearch.NsdeWiener.ConditionalGramInformation

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Consumers for the Gram compensation and its spectral residual
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerConditionalGramInformationRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- On two cells with two sine modes each, a diagonal of rank at most two
leaves at least a quarter of the square of the first eigenvalue as Gaussian
quadratic residual variance in the four-mode truncation. -/
theorem two_cells_two_modes_rank_two_residual
    (h : ℝ) (diagonal : Fin 4 → ℝ)
    (hDiagonal : ∀ i, 0 ≤ diagonal i ∧ diagonal i ≤ 1)
    (hRank : ∑ i, diagonal i ≤ 2) :
    let first := h ^ 2 / Real.pi ^ 2
    let selected : Finset (Fin 4) := {0, 1}
    let weight : Fin 4 → ℝ := fun i =>
      if i ∈ selected then first ^ 2 else (first / 4) ^ 2
    first ^ 2 / 4 ≤ 2 * ((∑ i, weight i) - ∑ i, weight i * diagonal i) := by
  let first := h ^ 2 / Real.pi ^ 2
  let selected : Finset (Fin 4) := {0, 1}
  let weight : Fin 4 → ℝ := fun i =>
    if i ∈ selected then first ^ 2 else (first / 4) ^ 2
  have hCard : selected.card = 2 := by decide
  have hMass : ∑ i, diagonal i ≤ (selected.card : ℝ) := by
    simpa [hCard] using hRank
  have hSelected (i : Fin 4) (hi : i ∈ selected) : first ^ 2 ≤ weight i := by
    simp only [weight, ite_eq_left hi, le_refl]
  have hUnselected (i : Fin 4) (hi : i ∉ selected) : weight i ≤ first ^ 2 := by
    simp only [weight, ite_eq_right hi]
    nlinarith only [sq_nonneg first]
  have hCapture := quadratic_spectral_capture_le_selected selected weight diagonal (first ^ 2)
    (sq_nonneg first) hSelected hUnselected hDiagonal hMass
  have hOnSelected : (∑ i ∈ selected, weight i) = ∑ _i ∈ selected, first ^ 2 :=
    Finset.sum_congr rfl (fun i hi => ite_eq_left hi)
  have hSelectedSum : (∑ i ∈ selected, weight i) = 2 * first ^ 2 := by
    rw [hOnSelected, Finset.sum_const, hCard, nsmul_eq_mul]; norm_num
  have h₀ : (0 : Fin 4) ∈ selected := by decide
  have h₁ : (1 : Fin 4) ∈ selected := by decide
  have h₂ : (2 : Fin 4) ∉ selected := by decide
  have h₃ : (3 : Fin 4) ∉ selected := by decide
  have hTotal : (∑ i, weight i) = 2 * first ^ 2 + first ^ 2 / 8 := by
    rw [Fin.sum_univ_four]
    simp only [weight, ite_eq_left h₀, ite_eq_left h₁, ite_eq_right h₂, ite_eq_right h₃]
    ring
  change first ^ 2 / 4 ≤ 2 * ((∑ i, weight i) - ∑ i, weight i * diagonal i)
  rw [hSelectedSum] at hCapture
  rw [hTotal]
  nlinarith only [hCapture]

/-- Combining the actual unit-cell increment and odd response changes
the integrated square by the signed term twice their physical product. -/
theorem endpoint_odd_conditional_energy_cross_term (increment oddMoment : ℝ) :
    let u := fun t : ℝ => increment * (t - 1 / 2)
    let v := fun t : ℝ => -60 * oddMoment * (2 * t ^ 3 - 3 * t ^ 2 + t)
    (∫ t in (0 : ℝ)..1, (u t + v t) ^ 2 - (u t) ^ 2 - (v t) ^ 2) =
      2 * increment * oddMoment := by
  dsimp only
  calc
    _ = ∫ t in (0 : ℝ)..1,
        (-120 * increment * oddMoment) * ((t - 1 / 2) * (2 * t ^ 3 - 3 * t ^ 2 + t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, centered_increment_odd_primitive_integral]
      ring

end QuantumAlgorithmResearchTests.NsdeWienerConditionalGramInformationRegression
