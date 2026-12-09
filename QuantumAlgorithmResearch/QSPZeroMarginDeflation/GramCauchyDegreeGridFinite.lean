import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreeGrid
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAccuracy
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimized
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Actual finite integer outputs at the computed grid, including whole-circle
correctness and the returned record's numerator-size bound. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped Matrix.Norms.L2Operator

/-- R73/G428: complete frozen finite returned-record contract. -/
theorem gram_cauchy_degree_grid_finite :
    ∀ (d t : ℕ) (input : GaussianDyadicInput d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  let a := gramCauchyDegreeFiniteOutput d t input
  (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    circleResidual (generalFloorInput (gaussianDyadicDecode input))
      (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
      (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
      circleCompletion (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  (∀ i : Fin (d + 1), (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
    (a.imagNumerator i).natAbs.size ≤ a.precision + 2) := by
  intro d t input hd hP
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianFourierPrecisions k s v
  let x := gaussianReencode input P.first
  let a := gramCauchyDegreeFiniteOutput d t input
  have hgrid := gram_cauchy_degree_grid_size d s
  have hQ := gram_cauchy_degree_grid_reference d s (gaussianDyadicDecode input) hd (by dsimp only [s]; omega) hP
  have hdata := gaussian_generated_data_accurate d k s v x (gaussianDyadicDecode input)
    (gaussian_reencode_error d _ input)
  have hout := general_floor_integer_output_error d k s v
    (gaussianComputedTwiddles P.first k) (gaussianComputedTwiddles P.log k)
    (gaussianComputedTwiddles P.half k) (gaussianComputedTwiddles P.last k) x (gaussianDyadicDecode input)
    (by have hfit := hgrid.2.1; change 2 * d < 2 ^ k at hfit; omega) hP hdata
  have hpow : (32 : ℝ) ≤ 2 ^ s := by
    simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 5 ≤ s by dsimp only [s]; omega)
  have hε1 : 16 / (2 : ℝ) ^ s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have herr := general_output_rounding_residual d (generalFloorInput (gaussianDyadicDecode input))
    (generalFloorOutput (gaussianDyadicDecode input) (1 / (2 : ℝ) ^ s) k) (gaussianDyadicDecode a)
    (16 / (2 : ℝ) ^ s) (by positivity) hε1 hQ.1
    (by
      intro z hz
      rw [show (16 / (2 : ℝ) ^ s) / 2 = 8 / (2 : ℝ) ^ s by ring]
      exact ((hQ.2 z hz).1).trans (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8) (by positivity)))
    (hout.2.1.trans (gaussian_integer_output_budget d k s))
  have hbudget : 16 / (2 : ℝ) ^ s ≤ 1 / (2 : ℝ) ^ t := by
    calc
      _ = (1 / 2 : ℝ) / (2 : ℝ) ^ t := by dsimp only [s]; rw [pow_add]; norm_num; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 1) (by positivity)
  refine ⟨hout.1, fun z hz => ⟨((herr z hz).1).trans hbudget, ((herr z hz).2).trans hbudget⟩, ?_⟩
  intro i
  have hn := gaussian_output_numerators_of_residual d a (generalFloorInput (gaussianDyadicDecode input))
    (fun z hz => ((herr z hz).1).trans hε1.le) i
  exact hn.2.2

/-- R73/G429: complete frozen finite returned-record contract. -/
theorem gram_cauchy_degree_grid_optimized :
    ∀ (d t : ℕ) (input : GaussianDyadicInput d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  let a := gramCauchyDegreeOptimizedOutput d t input
  (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    circleResidual (generalFloorInput (gaussianDyadicDecode input))
      (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
      (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
      circleCompletion (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  (∀ i : Fin (d + 1), (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
    (a.imagNumerator i).natAbs.size ≤ a.precision + 2) := by
  intro d t input hd hP
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let a := gramCauchyDegreeOptimizedOutput d t input
  have hgrid := gram_cauchy_degree_grid_size d s
  have hfit : d + 1 ≤ 2 ^ k := by
    have hh := hgrid.2.1
    change 2 * d < 2 ^ k at hh
    omega
  have hQ := gram_cauchy_degree_grid_reference d s (gaussianDyadicDecode input) hd (by dsimp only [s]; omega) hP
  have hout := gaussian_optimized_output_error d k s v input hfit hP
  change (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧ _ at hout
  have hpow : (32 : ℝ) ≤ 2 ^ s := by
    simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 5 ≤ s by dsimp only [s]; omega)
  have hε : 16 / (2 : ℝ) ^ s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have herr := general_output_rounding_residual d (generalFloorInput (gaussianDyadicDecode input))
    (generalFloorOutput (gaussianDyadicDecode input) (1 / (2 : ℝ) ^ s) k) (gaussianDyadicDecode a)
    (16 / (2 : ℝ) ^ s) (by positivity) hε hQ.1
    (by
      intro z hz
      rw [show (16 / (2 : ℝ) ^ s) / 2 = 8 / (2 : ℝ) ^ s by ring]
      exact ((hQ.2 z hz).1).trans (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8) (by positivity)))
    (hout.2.trans (gaussian_integer_output_budget d k s))
  have hbudget : 16 / (2 : ℝ) ^ s ≤ 1 / (2 : ℝ) ^ t := by
    calc
      _ = (1 / 2 : ℝ) / (2 : ℝ) ^ t := by dsimp only [s]; rw [pow_add]; norm_num; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  refine ⟨hout.1, fun z hz => ⟨((herr z hz).1).trans hbudget, ((herr z hz).2).trans hbudget⟩, ?_⟩
  intro i
  exact (gaussian_output_numerators_of_residual d a (generalFloorInput (gaussianDyadicDecode input))
    (fun z hz => ((herr z hz).1).trans hε.le) i).2.2

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
