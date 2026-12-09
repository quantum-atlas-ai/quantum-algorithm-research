module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramSharpAnnulusModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyAnnulus
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

private theorem sharp_family_eval (d : ℕ) (z : ℂ) :
    (generalFloorInput (gramSharpCoefficients d)).eval z = (1 + z ^ d) / 2 := by
  rw [generalFloorInput, laurentCoefficientPolynomial_eval]
  simp [gramSharpCoefficients, add_mul, Finset.sum_add_distrib]
  ring

private theorem sharp_family_scale (d : ℕ) : generalFloorScale (gramSharpCoefficients d) = 3 := by
  have cell (i : Fin (d + 1)) : |(gramSharpCoefficients d i).re| + |(gramSharpCoefficients d i).im| =
      (if i = 0 then (1 / 2 : ℝ) else 0) + (if i = Fin.last d then 1 / 2 else 0) := by
    unfold gramSharpCoefficients
    split_ifs <;> norm_num
  unfold generalFloorScale
  simp_rw [cell]
  simp [Finset.sum_add_distrib]
  norm_num

private theorem sharp_family_circle (d : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(generalFloorInput (gramSharpCoefficients d)).eval z‖ ≤ 1 := by
  rw [sharp_family_eval, norm_div]
  have h := norm_add_le (1 : ℂ) (z ^ d)
  simp only [norm_one, norm_pow, hz, one_pow] at h
  norm_num
  linarith

/-- R80/G463: actual finite input, legal on the circle and genuinely saturated. -/
theorem gram_sharp_family_certificate :
    ∀ d : ℕ,
  generalFloorScale (gramSharpCoefficients d) = 3 ∧
  (∀ z : ℂ, (generalFloorInput (gramSharpCoefficients d)).eval z = (1 + z ^ d) / 2) ∧
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gramSharpCoefficients d)).eval z‖ ≤ 1) ∧
  (generalFloorInput (gramSharpCoefficients d)).eval 1 = 1 := by
  intro d
  refine ⟨sharp_family_scale d, sharp_family_eval d, sharp_family_circle d, ?_⟩
  rw [sharp_family_eval]
  norm_num

/-- R80/G464: original finite-correlation profile, not an analytic surrogate. -/
theorem gram_sharp_profile_formula :
    ∀ (d : ℕ) (η : ℝ) (z : ℂ), z ≠ 0 →
  gramCauchyAnnulusProfile (gramSharpCoefficients d) η z =
    ((1 + (η : ℂ)) - (1 + z ^ d) * (1 + (z⁻¹) ^ d) / 4) / 3 := by
  intro d η z hz
  rw [gram_cauchy_annulus_profile_eq_actual d (gramSharpCoefficients d) η z hz, sharp_family_scale]
  unfold gramCauchyLaurent
  rw [sharp_family_eval, sharp_family_eval]
  have hs : star ((1 + (star z)⁻¹ ^ d) / 2) = (1 + (z⁻¹) ^ d) / 2 := by
    change (starRingEnd ℂ) ((1 + (star z)⁻¹ ^ d) / 2) = _
    simp only [map_div₀, map_add, map_pow, map_one, map_ofNat, map_inv₀,
      starRingEnd_apply, star_star]
  rw [hs]
  norm_num
  ring

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
