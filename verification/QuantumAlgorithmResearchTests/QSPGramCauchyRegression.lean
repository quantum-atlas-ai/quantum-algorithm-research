import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyEvenTail
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPGramCauchyRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- Independent complete literal G387.
example :
  (∀ (P : Polynomial ℂ) (d : ℕ) (r : ℝ),
    P.natDegree ≤ d → 1 ≤ r →
    (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1) →
    ∀ ζ : ℂ, r⁻¹ ≤ ‖ζ‖ → ‖ζ‖ ≤ r → ‖gramCauchyLaurent P ζ‖ ≤ r ^ d) ∧
  (∀ (P : Polynomial ℂ) (ζ : ℂ),
    gramCauchyLaurent P ((star ζ)⁻¹) = star (gramCauchyLaurent P ζ)) :=
  gram_cauchy_annulus_certificate
#print axioms gram_cauchy_annulus_certificate

-- Independent complete literal G388.
example :
  ∀ (P : Polynomial ℂ) (z : ℂ),
  (∀ w : ℂ, gramCauchyCoordinate P z w = gramCauchyLaurent P (z * Complex.exp w)) ∧
  AnalyticOnNhd ℂ (gramCauchyCoordinate P z) Set.univ :=
  gram_cauchy_coordinate_certificate
#print axioms gram_cauchy_coordinate_certificate

-- Independent complete literal G389.
example :
  ∀ (P : Polynomial ℂ) (z : ℂ), ‖z‖ = 1 → ∀ t : ℝ,
  gramCauchyCoordinate P z (t : ℂ) =
    P.eval (z * Complex.exp (t : ℂ)) * star (P.eval (z * Complex.exp (-(t : ℂ)))) ∧
  gramCauchyCoordinate P z (-(t : ℂ)) = star (gramCauchyCoordinate P z (t : ℂ)) ∧
  (gramCauchyCoordinate P z (-(t : ℂ))).re = (gramCauchyCoordinate P z (t : ℂ)).re ∧
  (gramCauchyCoordinate P z (-(t : ℂ))).im = -(gramCauchyCoordinate P z (t : ℂ)).im :=
  gram_cauchy_real_mirror_certificate
#print axioms gram_cauchy_real_mirror_certificate

-- Independent complete literal G390.
example :
  ∀ (P : Polynomial ℂ) (d : ℕ) (z : ℂ),
  0 < d → P.natDegree ≤ d →
  (∀ u : ℂ, ‖u‖ = 1 → ‖P.eval u‖ ≤ 1) → ‖z‖ = 1 →
  (∀ (R : ℝ) (w : ℂ), 0 ≤ R → ‖w‖ ≤ R →
    ‖gramCauchyCoordinate P z w‖ ≤ (Real.exp R) ^ d) ∧
  (∀ w : ℂ, ‖w‖ ≤ 1 / (d : ℝ) → ‖gramCauchyCoordinate P z w‖ ≤ Real.exp 1) :=
  gram_cauchy_degree_disk_certificate
#print axioms gram_cauchy_degree_disk_certificate

-- Independent complete literal G391.
example :
  ∀ (P : Polynomial ℂ) (d : ℕ) (z : ℂ),
  0 < d → P.natDegree ≤ d →
  (∀ u : ℂ, ‖u‖ = 1 → ‖P.eval u‖ ≤ 1) → ‖z‖ = 1 →
  (∀ n : ℕ, ‖gramCauchyCoefficient P d z n‖ ≤ Real.exp 1 * (d : ℝ) ^ n) ∧
  HasFPowerSeriesOnBall (gramCauchyCoordinate P z) (gramCauchySeries P d z) 0 ⊤ ∧
  (∀ w : ℂ, HasSum (fun n : ℕ => w ^ n * gramCauchyCoefficient P d z n)
    (gramCauchyCoordinate P z w)) :=
  gram_cauchy_coefficients_certificate
#print axioms gram_cauchy_coefficients_certificate

-- Independent complete literal G392.
example :
  ∀ (P : Polynomial ℂ) (d : ℕ) (z : ℂ) (t : ℝ),
  0 < d → P.natDegree ≤ d →
  (∀ u : ℂ, ‖u‖ = 1 → ‖P.eval u‖ ≤ 1) → ‖z‖ = 1 → (d : ℝ) * |t| < 1 →
  |(gramCauchyCoordinate P z (t : ℂ)).re - (gramCauchyCoordinate P z 0).re| ≤
    Real.exp 1 * ((d : ℝ) * |t|) ^ 2 / (1 - ((d : ℝ) * |t|) ^ 2) :=
  gram_cauchy_real_even_tail_certificate
#print axioms gram_cauchy_real_even_tail_certificate

-- Algebra is totalized at zero without adding a nonzero-phase premise.
example (P : Polynomial ℂ) (w : ℂ) :
    gramCauchyCoordinate P 0 w = gramCauchyLaurent P 0 := by
  simpa only [zero_mul, gramCauchyLaurent] using gram_cauchy_eq_actual P 0 w
example (P : Polynomial ℂ) : gramCauchyLaurent P 0 = star (gramCauchyLaurent P 0) := by
  simpa only [gramCauchyLaurent, star_zero, inv_zero] using gram_cauchy_reciprocal_star P 0
-- The actual coefficients reconstruct even the degenerate zero-phase function.
example (P : Polynomial ℂ) (w : ℂ) :
    HasSum (fun n : ℕ => w ^ n * gramCauchyCoefficient P 1 0 n) (gramCauchyCoordinate P 0 w) :=
  gram_cauchy_hasSum P 1 0 w (by decide)
-- Constants and zero input are admitted algebraically, without claiming radius 1/0.
example (z w : ℂ) : gramCauchyCoordinate (1 : Polynomial ℂ) z w = 1 := by
  simp [gramCauchyCoordinate]
example (z : ℂ) : gramCauchyLaurent (0 : Polynomial ℂ) z = 0 := by
  simp [gramCauchyLaurent]
-- Symmetrization is a complex even-part identity, valid for every complex w.
example (P : Polynomial ℂ) (d : ℕ) (z w : ℂ) (hd : 0 < d) :
    HasSum (fun n : ℕ => w ^ (2 * n) * gramCauchyCoefficient P d z (2 * n))
      ((gramCauchyCoordinate P z w + gramCauchyCoordinate P z (-w)) / 2) :=
  gram_cauchy_even_hasSum P d z w hd
-- A genuine full-complex evenness assertion is deliberately not introduced.
example (P : Polynomial ℂ) (d : ℕ) (z : ℂ) (hd : 0 < d)
    (hp : P.natDegree ≤ d) (hP : ∀ u : ℂ, ‖u‖ = 1 → ‖P.eval u‖ ≤ 1) (hz : ‖z‖ = 1) :
    |(gramCauchyCoordinate P z (0 : ℂ)).re - (gramCauchyCoordinate P z 0).re| ≤
      Real.exp 1 * ((d : ℝ) * |(0 : ℝ)|) ^ 2 / (1 - ((d : ℝ) * |(0 : ℝ)|) ^ 2) :=
  gram_cauchy_real_even_tail_certificate P d z 0 hd hp hP hz (by simp)
-- A bounded genuinely complex polynomial: the mirrored values need not be equal.
private noncomputable def complexLinear : Polynomial ℂ :=
  Polynomial.C ((1 : ℂ) / 2) + Polynomial.C (Complex.I / 2) * Polynomial.X
private theorem complexLinear_circle_bound (u : ℂ) (hu : ‖u‖ = 1) :
    ‖complexLinear.eval u‖ ≤ 1 := by
  simp only [complexLinear, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  calc
    _ ≤ ‖(1 : ℂ) / 2‖ + ‖(Complex.I / 2) * u‖ := norm_add_le _ _
    _ = 1 := by rw [norm_mul, hu]; norm_num
private theorem complexLinear_at_log_two :
    gramCauchyCoordinate complexLinear 1 (Real.log 2 : ℂ) = (1 : ℂ) / 2 + 3 * Complex.I / 8 := by
  rw [gram_cauchy_eq_actual, one_mul, ← Complex.ofReal_exp,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num [complexLinear, Complex.ext_iff]
example : gramCauchyCoordinate complexLinear 1 (-(Real.log 2 : ℂ)) ≠
    gramCauchyCoordinate complexLinear 1 (Real.log 2 : ℂ) := by
  rw [gram_cauchy_real_mirror complexLinear 1 (by norm_num) (Real.log 2), complexLinear_at_log_two]
  norm_num [Complex.ext_iff]
example (u : ℂ) (hu : ‖u‖ = 1) : ‖complexLinear.eval u‖ ≤ 1 := complexLinear_circle_bound u hu
end Qatlib.Tests.QSPGramCauchyRegression
