import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramSharpAnnulusZeros
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPGramSharpAnnulusRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- Independent full frozen type G463.
example :
  ∀ d : ℕ,
  generalFloorScale (gramSharpCoefficients d) = 3 ∧
  (∀ z : ℂ, (generalFloorInput (gramSharpCoefficients d)).eval z = (1 + z ^ d) / 2) ∧
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gramSharpCoefficients d)).eval z‖ ≤ 1) ∧
  (generalFloorInput (gramSharpCoefficients d)).eval 1 = 1 :=
  gram_sharp_family_certificate
#print axioms gram_sharp_family_certificate

-- Independent full frozen type G464.
example :
  ∀ (d : ℕ) (η : ℝ) (z : ℂ), z ≠ 0 →
  gramCauchyAnnulusProfile (gramSharpCoefficients d) η z =
    ((1 + (η : ℂ)) - (1 + z ^ d) * (1 + (z⁻¹) ^ d) / 4) / 3 :=
  gram_sharp_profile_formula
#print axioms gram_sharp_profile_formula

-- Independent full frozen type G465.
example :
  ∀ η : ℝ, 0 < η → η ≤ 1 / 8 →
  0 < gramSharpStep η ∧ gramSharpStep η ≤ 1 ∧
    (gramSharpStep η) ^ 2 = 4 * η * (1 + gramSharpStep η) :=
  gram_sharp_parameter_certificate
#print axioms gram_sharp_parameter_certificate

-- Independent full frozen type G466.
example :
  ∀ (d : ℕ) (η : ℝ), 0 < d → 0 < η → η ≤ 1 / 8 →
  let r := gramSharpRadius d η
  1 < r ∧ r ^ d = 1 + gramSharpStep η ∧
  gramCauchyAnnulusProfile (gramSharpCoefficients d) η (r : ℂ) = 0 ∧
  gramCauchyAnnulusProfile (gramSharpCoefficients d) η (r : ℂ)⁻¹ = 0 :=
  gram_sharp_reciprocal_zeros
#print axioms gram_sharp_reciprocal_zeros

-- Independent full frozen type G467.
example :
  ∀ (d : ℕ) (η : ℝ), 0 < d → 0 < η → η ≤ 1 / 8 →
  Real.sqrt η / d ≤ gramSharpWidth d η ∧
    gramSharpWidth d η ≤ 4 * Real.sqrt η / d :=
  gram_sharp_width_bounds
#print axioms gram_sharp_width_bounds

-- Independent full frozen type G468.
example :
  ∀ (d : ℕ) (η ρ : ℝ), 0 < d → 0 < η → η ≤ 1 / 8 →
  16 * gramCauchyAnnulusWidth d η ≤ ρ →
  let p := gramSharpCoefficients d
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) ∧
  (generalFloorInput p).eval 1 = 1 ∧
  (∃ z : ℂ, z ≠ 0 ∧ Real.exp (-ρ) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp ρ ∧
    gramCauchyAnnulusProfile p η z = 0) ∧
  ¬ (∀ z : ℂ, Real.exp (-ρ) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp ρ →
    gramCauchyAnnulusProfile p η z ≠ 0) :=
  gram_sharp_annulus_obstruction
#print axioms gram_sharp_annulus_obstruction

-- Actual finite coefficients, not a caller-supplied norm or unknown factor.
example : gramSharpCoefficients 1 0 = (1 / 2 : ℂ) := by norm_num [gramSharpCoefficients]
example : gramSharpCoefficients 1 (Fin.last 1) = (1 / 2 : ℂ) := by norm_num [gramSharpCoefficients]
example : gramSharpCoefficients 0 0 = (1 : ℂ) := by norm_num [gramSharpCoefficients]

-- Degree zero is a consistent constant family, not a positive-degree zero theorem.
example (z : ℂ) : (generalFloorInput (gramSharpCoefficients 0)).eval z = 1 := by
  simpa using (gram_sharp_family_certificate 0).2.1 z
example (η : ℝ) : gramCauchyAnnulusProfile (gramSharpCoefficients 0) η 1 = (η : ℂ) / 3 := by
  rw [gram_sharp_profile_formula 0 η 1 (by norm_num)]
  ring

-- Concrete ORIGINAL finite-correlation profile zeros at eta=1/8, d=1.
example : gramCauchyAnnulusProfile (gramSharpCoefficients 1) (1 / 8) (2 : ℂ) = 0 := by
  rw [gram_sharp_profile_formula 1 (1 / 8) 2 (by norm_num)]
  norm_num
example : gramCauchyAnnulusProfile (gramSharpCoefficients 1) (1 / 8) (1 / 2 : ℂ) = 0 := by
  rw [gram_sharp_profile_formula 1 (1 / 8) (1 / 2) (by norm_num)]
  norm_num
example (d : ℕ) (η : ℝ) : Real.log (gramSharpRadius d η) = gramSharpWidth d η := by
  simp only [gramSharpRadius, Real.log_exp]

-- The actual zero defeats strictly positive real part on the same closed annulus.
example (d : ℕ) (η ρ : ℝ) (hd : 0 < d) (hη : 0 < η) (hη1 : η ≤ 1 / 8)
    (hρ : 16 * gramCauchyAnnulusWidth d η ≤ ρ) :
    ¬ (∀ z : ℂ, Real.exp (-ρ) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp ρ →
      0 < (gramCauchyAnnulusProfile (gramSharpCoefficients d) η z).re) := by
  obtain ⟨_, _, ⟨z, _hz, hl, hu, he⟩, _⟩ := gram_sharp_annulus_obstruction d η ρ hd hη hη1 hρ
  intro hpos
  have h := hpos z ⟨hl, hu⟩
  rw [he] at h
  exact (lt_irrefl 0) h
-- A zero-free-annulus obstruction is NOT an all-algorithms lower bound:
-- this same structured family has an elementary exact complement at eta=0.
example (d : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(generalFloorInput (gramSharpCoefficients d)).eval z‖ ^ 2 +
      ‖((1 - z ^ d) / 2 : ℂ)‖ ^ 2 = 1 := by
  rw [(gram_sharp_family_certificate d).2.1 z]
  have h := parallelogram_law_with_norm ℂ (1 : ℂ) (z ^ d)
  simp only [norm_one, norm_pow, hz, one_pow] at h
  norm_num [norm_div]
  nlinarith only [h]
#print axioms gramSharpCoefficients
#print axioms gramSharpRadius
end Qatlib.Tests.QSPGramSharpAnnulusRegression
