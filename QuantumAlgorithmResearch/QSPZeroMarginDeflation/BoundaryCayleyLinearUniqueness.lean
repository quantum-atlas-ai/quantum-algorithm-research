import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyLinearCircle
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyLinearShape
set_option backward.isDefEq.respectTransparency false
/-! All-contact uniqueness for a successful execution of the actual rational
locator. Its derived Bezout identity applies to every real common root, and
its actual nonzero linear output then fixes the coordinate uniquely. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Full G2: the full-circle bound promotes actual-locator success to
uniqueness among ALL original unit-circle contacts. No mathematical gcd-degree
promise or supplied root certificate is required. -/
theorem boundary_cayley_linear_contact_unique_certificate :
    ∀ (p : BoundaryCayleyInput) (r : BoundaryCayleyContactResult),
      boundaryCayleyContactRun p = some r →
      (∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1) →
      ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1 →
        z = boundaryCayleyContactPoint r := by
  intro p r hrun hbound z hz hcontact
  obtain ⟨a, b, hD, hc, hb, hg, hr⟩ := boundary_cayley_linear_contact_extract p r hrun
  obtain ⟨t, ht, hroot, hder⟩ :=
    boundary_cayley_linear_contact_real_common_root p hD hc hbound z hz hcontact
  obtain ⟨_, _, u, v, hbez⟩ := boundary_cayley_rat_euclid_soundness_certificate
    (boundaryCayleyRatSource p) (boundaryCayleyRatDerivativeSource p) [a, b] hg
  have hgroot : (boundaryCayleyRatPolynomial [a, b]).eval₂ (Rat.castHom ℝ) t = 0 := by
    rw [hbez, eval₂_add, eval₂_mul, eval₂_mul, boundary_cayley_rat_derivative_source]
    change u.eval₂ (Rat.castHom ℝ) t *
        (boundaryCayleyRatSourcePolynomial p).eval₂ (Rat.castHom ℝ) t +
      v.eval₂ (Rat.castHom ℝ) t *
        (boundaryCayleyRatSourcePolynomial p).derivative.eval₂ (Rat.castHom ℝ) t = 0
    rw [hroot, hder, mul_zero, mul_zero, zero_add]
  have hlinear : (a : ℝ) + t * (b : ℝ) = 0 := by
    simpa only [boundaryCayleyRatPolynomial, eval₂_add, eval₂_mul, eval₂_C,
      eval₂_X, eval₂_zero, mul_zero, add_zero, Rat.coe_castHom] using hgroot
  have hbReal : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have htcoordinate : t = ((-a / b : ℚ) : ℝ) := by
    push_cast
    apply (eq_div_iff hbReal).2
    linarith only [hlinear]
  rw [ht, hr, boundary_cayley_rat_contact_build_point, htcoordinate]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
