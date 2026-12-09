import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationInput
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationDecode
set_option backward.isDefEq.respectTransparency false
/-! One-sided deficit transport through the actual clear-and-rotate matrix.
The old-array hypothesis is an internal composition premise, not an executable
input or an extra premise of the full actual-run signed contract. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Every actual source contact transports an underfitting finite array for the
rotated input to an underfitting finite array for the unchanged original input.
The fixed positive scale is at most one, so denominator clearing cannot add
energy. No source promise, canonical certificate or caller root is required. -/
theorem boundary_cayley_rotation_underfit_transfer
    (p : BoundaryCayleyInput) (r : BoundaryCayleyContactResult)
    (a : GaussianDyadicArray 2) (s : ℕ)
    (hr : boundaryCayleyContactRun p = some r)
    (oldUnderfit : ∀ w : ℂ, ‖w‖ = 1 →
      0 ≤ 1-‖(boundaryCayleyInputPolynomial (boundaryCayleyRotateInput p r)).eval w‖^2-
        ‖(boundaryCayleyArrayPolynomial a).eval w‖^2) :
    ∀ z : ℂ, ‖z‖ = 1 →
      0 ≤ 1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-
        ‖(boundaryCayleyArrayPolynomial (boundaryCayleyClearRotate r a s)).eval z‖^2 := by
  obtain ⟨hD, _, _, _, _, hE, hunit, _⟩ :=
    boundary_cayley_rat_contact_soundness_certificate p r hr
  obtain ⟨_, _, _, hgamma, hgammaOne, _, _, _, hdecode⟩ :=
    boundary_cayley_rotation_output_certificate r a s hE
  have hcancel : boundaryCayleyContactPoint r * star (boundaryCayleyContactPoint r) = 1 := by
    simpa only [Complex.star_def, hunit, one_pow, Complex.ofReal_one] using
      Complex.mul_conj' (boundaryCayleyContactPoint r)
  have hgammaSq : (boundaryCayleyRotationGamma r s)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hgamma.le hgammaOne 2
  intro z hz
  have hrotUnit : ‖star (boundaryCayleyContactPoint r) * z‖ = 1 := by
    rw [norm_mul, norm_star, hunit, hz, one_mul]
  have hOld := oldUnderfit (star (boundaryCayleyContactPoint r) * z) hrotUnit
  rw [boundary_cayley_rotation_input_eval p r hD hE,
    ← mul_assoc, hcancel, one_mul] at hOld
  have hnorm :
      ‖(boundaryCayleyArrayPolynomial (boundaryCayleyClearRotate r a s)).eval z‖^2 =
        (boundaryCayleyRotationGamma r s)^2 *
          ‖(boundaryCayleyArrayPolynomial a).eval (star (boundaryCayleyContactPoint r) * z)‖^2 := by
    rw [hdecode]
    simp only [eval_mul, eval_C, boundaryCayleyRotationPullback, eval_comp, eval_X,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hgamma, mul_pow]
  have hshrink := mul_le_mul_of_nonneg_right hgammaSq
    (sq_nonneg ‖(boundaryCayleyArrayPolynomial a).eval
      (star (boundaryCayleyContactPoint r) * z)‖)
  rw [hnorm]
  nlinarith only [hOld, hshrink]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
end
