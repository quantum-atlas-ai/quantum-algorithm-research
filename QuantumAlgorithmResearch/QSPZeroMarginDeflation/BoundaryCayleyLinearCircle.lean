import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyLinearSourceModel
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
set_option backward.isDefEq.respectTransparency false
/-! Whole-circle contact transport for the unchanged rational locator.
The original bound makes its real source nonnegative; every source zero is
therefore also a derivative zero. No root certificate is assumed. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- The finite chart covers every unit point except its explicitly omitted pole.
The coordinate inverse is the real part of `I * (1 + z) / (1 - z)`. -/
theorem boundary_cayley_linear_circle_coverage (z : ℂ) (hz : ‖z‖ = 1)
    (hz1 : z ≠ 1) : ∃ t : ℝ, z = boundaryCayleyPoint t := by
  exact ⟨(Complex.I * (1 + z) / (1 - z)).re,
    (boundary_cayley_point_inverse z hz hz1).symm⟩

/-- A whole-circle bound for the original polynomial is a nonnegativity
statement for the actual rational source at every real coordinate. -/
theorem boundary_cayley_linear_source_nonneg (p : BoundaryCayleyInput)
    (hD : 0 < p.denominator)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1)
    (t : ℝ) : 0 ≤ (boundaryCayleyRatSourcePolynomial p).eval₂ (Rat.castHom ℝ) t := by
  rw [boundary_cayley_rat_source_eval₂_real, boundary_cayley_original_defect p hD t]
  have hb := hbound (boundaryCayleyPoint t) (boundary_cayley_known_pole_point_norm t)
  have hs : ‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyPoint t)‖ ^ 2 ≤ (1 : ℝ) := by
    simpa only [one_pow] using
      (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).2 hb
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sub_nonneg.mpr hs)

/-- Nonnegativity makes a real root a local minimum, so its ordinary polynomial
 derivative vanishes. The rational derivative is transported through `map`. -/
theorem boundary_cayley_linear_source_derivative_zero (p : BoundaryCayleyInput)
    (hD : 0 < p.denominator)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1)
    (t : ℝ)
    (hroot : (boundaryCayleyRatSourcePolynomial p).eval₂ (Rat.castHom ℝ) t = 0) :
    (boundaryCayleyRatSourcePolynomial p).derivative.eval₂ (Rat.castHom ℝ) t = 0 := by
  let q : Polynomial ℝ := (boundaryCayleyRatSourcePolynomial p).map (Rat.castHom ℝ)
  have hqroot : q.eval t = 0 := by
    simpa only [q, ← Polynomial.eval₂_eq_eval_map] using hroot
  have hmin : IsLocalMin (fun x : ℝ => q.eval x) t := by
    apply Filter.Eventually.of_forall
    intro x
    change q.eval t ≤ q.eval x
    rw [hqroot]
    simpa only [q, ← Polynomial.eval₂_eq_eval_map] using
      boundary_cayley_linear_source_nonneg p hD hbound x
  have hder : q.derivative.eval t = 0 := hmin.hasDerivAt_eq_zero (q.hasDerivAt t)
  simpa only [q, Polynomial.derivative_map, ← Polynomial.eval₂_eq_eval_map] using hder

/-- A positive quartic coefficient excludes a contact at the omitted pole.
This is the original-input identity at one, not a finite-chart assertion. -/
theorem boundary_cayley_linear_contact_ne_one (p : BoundaryCayleyInput)
    (hD : 0 < p.denominator) (hc : 0 < (boundaryCayleyDefect p).c4)
    (z : ℂ) (hcontact : ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1) : z ≠ 1 := by
  intro hz
  subst z
  have he := boundary_cayley_original_defect_one p hD
  rw [hcontact, one_pow, sub_self, mul_zero] at he
  have hcReal : (0 : ℝ) < (boundaryCayleyDefect p).c4 := by exact_mod_cast hc
  exact (ne_of_gt hcReal) he.symm

/-- Every original contact has a real source root and derivative root under
the full-circle bound; the positive leading coefficient handles the pole. -/
theorem boundary_cayley_linear_contact_real_common_root (p : BoundaryCayleyInput)
    (hD : 0 < p.denominator) (hc : 0 < (boundaryCayleyDefect p).c4)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1)
    (z : ℂ) (hz : ‖z‖ = 1)
    (hcontact : ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1) :
    ∃ t : ℝ, z = boundaryCayleyPoint t ∧
      (boundaryCayleyRatSourcePolynomial p).eval₂ (Rat.castHom ℝ) t = 0 ∧
      (boundaryCayleyRatSourcePolynomial p).derivative.eval₂ (Rat.castHom ℝ) t = 0 := by
  obtain ⟨t, ht⟩ := boundary_cayley_linear_circle_coverage z hz
    (boundary_cayley_linear_contact_ne_one p hD hc z hcontact)
  have hroot : (boundaryCayleyRatSourcePolynomial p).eval₂ (Rat.castHom ℝ) t = 0 := by
    rw [boundary_cayley_rat_source_eval₂_real, boundary_cayley_original_defect p hD t,
      ← ht, hcontact, one_pow, sub_self, mul_zero]
  exact ⟨t, ht, hroot, boundary_cayley_linear_source_derivative_zero p hD hbound t hroot⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
