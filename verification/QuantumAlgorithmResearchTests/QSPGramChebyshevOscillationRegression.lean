import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramChebyshevOscillation
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPGramChebyshevOscillationRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- The original input, every real displacement, and no derivative oracle.
example : ∀ (d : ℕ) (p : Fin (d+1) → ℂ),
  (∀ w : ℂ, ‖w‖=1 → ‖(generalFloorInput p).eval w‖ ≤ 1) →
  ∀ (z : ℂ) (t : ℝ), ‖z‖=1 →
    |(gramCauchyLaurent (generalFloorInput p) ((Real.exp t:ℂ)*z)).re -
      ‖(generalFloorInput p).eval z‖^2| ≤ Real.sinh ((d:ℝ)*t/2)^2 :=
  gram_chebyshev_radial_oscillation
#print axioms gram_chebyshev_radial_oscillation

-- Negative displacements are covered by the same full theorem.
example (d : ℕ) (p : Fin (d+1) → ℂ)
    (hP : ∀ w : ℂ, ‖w‖=1 → ‖(generalFloorInput p).eval w‖ ≤ 1)
    (z : ℂ) (hz : ‖z‖=1) (t : ℝ) :
    |(gramCauchyLaurent (generalFloorInput p) ((Real.exp (-t):ℂ)*z)).re -
      ‖(generalFloorInput p).eval z‖^2| ≤ Real.sinh ((d:ℝ)*t/2)^2 := by
  have h := gram_chebyshev_radial_oscillation d p hP z (-t) hz
  simpa only [mul_neg,neg_div,Real.sinh_neg,neg_sq] using h

-- Zero bandwidth has no radial oscillation, including outside any bounded annulus.
example (p : Fin 1 → ℂ)
    (hP : ∀ w : ℂ, ‖w‖=1 → ‖(generalFloorInput p).eval w‖ ≤ 1)
    (z : ℂ) (hz : ‖z‖=1) (t : ℝ) :
    (gramCauchyLaurent (generalFloorInput p) ((Real.exp t:ℂ)*z)).re =
      ‖(generalFloorInput p).eval z‖^2 := by
  have h := gram_chebyshev_radial_oscillation 0 p hP z t hz
  simpa only [Nat.cast_zero,zero_mul,zero_div,Real.sinh_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,abs_nonpos_iff,sub_eq_zero] using h

-- Concrete nonconstant saturated input, not a zero-input-only consumer.
example : |(gramCauchyLaurent (generalFloorInput (gramSharpCoefficients 1)) (2:ℂ)).re-1| = (1/8:ℝ) := by
  have hv := (gram_sharp_family_certificate 1).2.1
  unfold gramCauchyLaurent
  rw [hv,hv]
  norm_num

end Qatlib.Tests.QSPGramChebyshevOscillationRegression
